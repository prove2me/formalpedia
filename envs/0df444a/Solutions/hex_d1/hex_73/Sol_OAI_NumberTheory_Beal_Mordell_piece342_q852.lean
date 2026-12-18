-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece342_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:04.393025+00:00
-- url     : https://prove2.me/submissions/de58f2e0-d7de-4ac6-927b-a87ea254aa4f

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0a.hex_3d.Def_OAIQ852BL006
import Definitions.hex_6b.hex_8b.Def_OAIQ852BL009
import Theorems.hex_f1.hex_aa.Thm_OAI_NumberTheory_Beal_Mordell_Check_fast_eq_q852
import Theorems.hex_5d.hex_75.Thm_OAI_NumberTheory_Beal_Mordell_Check_sound_q852

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Certificate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certificate

Kernel-checked proof of the finite exclusion. Each large integer literal
below is a tape of witness data for a piece of the search. We rely on Lean
kernel reduction on naturals. Each piece certifies that the optimized
checker returned exactly 1 (success) on its interval and tape: this proof
of equality is just reflexivity.

The Python in the comment is for reproducibility of the data; **not**
used by Lean and **not** needed to trust the proof.

### How the data was found (explanation only)

The checker proofs don't depend on any of this. To find a witness for a
form, exponent, and line information (if applicable), the idea is:

* Look for a projective root of the cubic mod T (respecting the line
  mod 3 when supplied). Use Newton lifting. For a simple starting value,
  use coordinates adapted to the Hessian, which should have rank one
  mod |z|: take a basis v,w with H(v) a unit and w in the kernel.
  One can then expect F(v+xw) to look quite linear mod |z|. If 3 divides
  z, divide out a 3 and use the line for any ambiguity.
* Take the lattice of vectors aligned with the root mod T (mod T/3 if
  divisible by 3). We choose a short vector in the lattice in a suitable
  metric via binary lattice reduction, and take the primitive part.
  This is to trade off good archimedean behavior against large gcd of
  F with T (still giving a good lower bound on the determinant).
* For a radial witness, use the same positive metric as in Reduction.
  For angular witnesses targeting L < H(t) ≤ U, seek vectors near each
  real projective root r. Heuristic: write x = h(r,p), y = det(p,r).
  By the bracket and syzygy,

      H(p) = (x² − z y²) / H(r),
      F(p)² = y² (3 x² + z y²)² / H(r)³.

  Near r, dividing the left side of the angular test inequality by
  2 H(p)² gives approximately

      (T² x² + 9 U L² y²) / H(r).

  Thus a natural metric for the shortest-vector call. Limit the band
  width by trial and error, to have the checks pass.
-/

/-
Python 3.10+. Prints the section between BEGIN/END markers below.

from math import gcd, isqrt

TOP = 93750000000
DIRS = ((1,0), (0,1), (1,1), (1,-1))
BIAS = 2**19

def add(p, n, q):
    return p[0] + n*q[0], p[1] + n*q[1]

def det(p, q):
    return p[0]*q[1] - p[1]*q[0]

def dehom(p):
    x, y = p
    n = gcd(x, y) * (-1 if x < 0 else 1)
    return x//n, y//n

def gauss(p, q, dot):
    # Shorten q by p; repeat until reduced.
    a, b, c = dot(p,p), dot(p,q), dot(q,q)
    for _ in range(1000):
        if a > c:
            a, c, p, q = c, a, q, p
        if 2*abs(b) <= a:
            return p, q
        k = (2*b + a) // (2*a)
        q = add(q, -k, p)
        c += k*(k*a - 2*b)
        b -= k*a
    raise ValueError("reduction")

def lattice(Z, F, dot, T, line):
    # Find F(v + Xw) = 0 mod T. Adapt the basis to make this easy.
    v = next((1,y) for y in range(Z) if gcd(Z, dot((1,y), (1,y))) == 1)
    k = dot(v,(0,1))*pow(dot(v,v), -1, Z) % Z
    w = add((0,1), -k, v)
    g = gcd(Z,3)
    # Interpolate F(v + Xw)/g. Then linear start and Newton lift.
    a, d = F(v)//g, F(w)//g
    plus, minus = F(add(v,1,w))//g, F(add(v,-1,w))//g
    b, c = (plus-minus)//2 - d, (plus+minus)//2 - a
    s = Z//g
    x = -a*pow(b, -1, s) % s
    if line and s % 3:
        x = next(t for t in range(x,3*s,s) if det(add(v,t,w), line) % 3 == 0)
        s *= 3
    while s < T//g:
        # All prime factors now present.
        s = gcd(s*s, T//g)
        deriv = b + x*(2*c + x*3*d)
        x = (x - (a+x*(b+x*(c+x*d)))*pow(deriv, -1, s)) % s
    return add(v,x,w), add((0,0),s,w)

def roots(a,b,c,d,z):
    # Integer approximations to real roots used to aim witnesses.
    D = 2**180
    if a == 0:
        yield (1,0)
        if z < 0:
            v = isqrt((9*c*c - 12*b*d)*D*D)
            yield (-3*c*D-v, 6*b*D)
            yield (-3*c*D+v, 6*b*D)
        return
    extrema = []
    if z < 0:
        v = isqrt((b*b - a*c)*D*D)
        extrema = [(-b*D-v)//a, (-b*D+v)//a]
    stop = (2 + 3*b + 3*abs(c) + abs(d))*D
    b,c,d = 3*b*D, 3*c*D**2, d*D**3
    up = True
    for lo,hi in zip([-stop]+extrema, extrema+[stop]):
        while hi-lo > 1:
            x = (lo+hi)//2
            if (d+x*(c+x*(b+x*a)) >= 0) == up:
                hi = x
            else:
                lo = x
        yield (hi,D)
        up = not up

def solve(tape, z, roots, F, dot, m, T, line):
    Z, weight = abs(z), z + abs(z)

    def metric(r,s,t):
        return lambda p,q: s*dot(p,r)*dot(q,r) + t*det(p,r)*det(q,r)

    radial_metric = dot if z < 0 else metric(roots[0], 1, z)
    p,q = gauss(*lattice(Z, F, dot, T, line), radial_metric)

    def stats(v):
        f,h = F(v), dot(v,v)
        k = 1 if line and det(v,line) % 3 == 0 else 3
        n = gcd(T,f)
        return f,h, n//gcd(n, 3*(k*h)**m), h**3 + weight*f*f

    def emit(b, vectors):
        tape.append((7,b))
        for x,y in vectors:
            n = max(x.bit_length()-1, y.bit_length())
            tape.extend([(6,n), (n+1,x), (n+1,y + 2**n)])

    def band(L,U):
        vs = []
        for r in roots:
            t,_ = gauss(p,q, metric(r, T*T, 9*U*L*L))
            v = dehom(t)
            f,h,M,S = stats(v)
            if 2*(L*L*U*f*f + T*T*S) >= (M*L*h)**2:
                return
            vs.append(v)
        if z < 0:
            r,s,t = vs
            if dot(r,s)*dot(s,t)*dot(t,r) > 0:
                return
        return vs

    v = dehom(p)
    f,h,M,S = stats(v)
    b = next(i for i in range(64,-1,-1)
             if S*(2**(3*i) + weight*T*T) < (Z*M*M)**3)
    emit(b, [v])
    while b < 64:
        for i in range(64,b,-1):
            vs = band(2**b, 2**i)
            if vs:
                emit(i, vs)
                b = i
                break
        else:
            raise ValueError("band")

def leaf(a,b,c,d,tape):
    # Mirrors 'form', 'sieve'. If no tape, just for chunk cost.
    if (b*c-a*d) % 2:
        return 2
    A,B,C = b*b-a*c, (b*c-a*d)//2, c*c-b*d
    z = B*B-A*C
    Z = abs(z)
    cost = 4
    if Z<2 or 3*A*A > 4*Z or 27*a**4 > 256*Z or gcd(A,B,C) != 1:
        return cost

    def F(p):
        x,y = p
        return a*x**3 + 3*x*y*(b*x+c*y) + d*y**3

    def dot(p,q):
        (x,y),(u,v) = p,q
        return A*x*u + B*(x*v+y*u) + C*y*v

    aims = None
    for m in range(5,84):
        T = Z**m
        if T*T*Z > 2**167:
            break
        cost += 5
        if Z % 3:
            lines = [None] if any(F(v)%9 in (T%9, -T%9) for v in DIRS) else []
        else:
            lines = [v for v in DIRS if F(v)%9 == 0 and dot(v,v)%3]
        for r in lines:
            cost += 9 if T.bit_length() > 60 else 25
            if tape is not None:
                if aims is None:
                    aims = list(roots(a,b,c,d,z))
                solve(tape, z, aims, F, dot, m, T, r)
    return cost

def digit_info(pref):
    if not pref:
        return 3750000000, 25, lambda a: a
    if len(pref)==1:
        a, = pref
        return 150000000, (a or 14), lambda b: b-(a==0)
    if len(pref)==2:
        a,b = pref
        return 300000, (445 if a else 2*b), lambda c: 222-(b*b-a*c) if a else c
    a,b,c = pref
    bound = 37169 if a else min(37169, 204*b*b)
    A = b*b-a*c

    def digit(d):
        t = b*c-a*d
        if 2*b*A-a*t < 0:
            return -1
        return max(-1, 4*bound + t*t - 4*A*(c*c-b*d))

    return 1, 8*bound+1, digit

def scan(left, right, tape, pref=(), key=0):
    # Mirrors 'search'. Emit tape and yield cost events.
    if len(pref)==4:
        yield key, leaf(*pref,tape)
        return
    w,n,digit = digit_info(pref)

    def lower(k):
        x,y = -BIAS, BIAS-1
        while y-x > 1:
            m = (x+y)//2
            if digit(m) < k:
                x = m
            else:
                y = m
        return y

    yield key, 8
    i = lower(min(n, max(0,(left-key)//w)))-1
    j = lower(min(n, (right-key+w-1)//w))
    if tape is not None:
        tape.extend([(20,i+BIAS), (20,j+BIAS)])
    for x in range(i+1,j):
        yield from scan(left, right, tape, pref+(x,), key+w*digit(x))

def chunks():
    left = cost = 0
    for key,c in scan(0, TOP, None):
        if cost+c > 3000 and key > left:
            yield left,key
            left,cost = key,0
        cost += c
    yield left,TOP

def join(i,j,depth=0):
    if i+1 == j:
        return f"piece{i}"
    m = (i+j)//2
    sep = ("\n" + "  "*(depth+2)) if j-i > 4 else " "
    return "(Chunk.join" + sep + join(i,m,depth+1) + sep + join(m,j,depth+1) + ")"

def generate():
    for i,(left,right) in enumerate(chunks()):
        tape = []
        for _ in scan(left, right, tape):
            pass
        n = 1
        for b,x in reversed(tape):
            n = n*2**b + x
        print(f"private theorem piece{i} : Chunk {left} {right} :=\n"
              f"  certify {hex(n)} (by inline_nat_rfl)\n")
    print("public theorem exclusion : Exclusion :=")
    print("  Chunk.all\n  " + join(0,i+1))

generate()

-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mordell

private theorem certify {l r : ℕ} (tape : ℕ) (h : Check.fast l r tape = 1) :
    Chunk l r := by
  rw [Check.fast_eq_q852] at h
  exact Check.sound_q852 ⟨tape, h.symm ▸ Nat.one_ne_zero⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem piece342_q852_oai : Chunk 11470054548 11471853848 :=
  certify 0x11343ea0f5607f215278e06870e012c187151bb032b1092744131529902380bcb5624de8894a0ec01b94e3debb111a02ca6480aa09b73ae183859170c05060232c276c646369b6f54180caa7b8e00aa8cc49c634e6448990a2e339a00721309b79dbcf41ec3005b59791222f6fd1a7279a06eca68d6414aaed240663647fe20bad3ad9200ddbf017c75ff2c9b040257a94b4aa42b9685be48096fe33f235f6bb36d13a866e4a510a81f6480c3ae0e733a82bd34fc024b9bac73d19f8c05ea34a2c80ed3af5e94c336cbe2e70b0990270c1d89b36681b4d9651ffb62cc5ae24f96ef895ef850a65805b999a3a49b10156fc0255f6a44f69347b00a4e1fae01c6fa3444786aaee3b3b70e17d1127b3820d479e039e102cbc291aec95eeafd64ab6f43764638010abf063e23df610fc037e601d5db990b721af849ec819631e1a830d46b4f08a37482d495a9e601239a03f513ea34cdeb33800188000565f9f541cf61c9cddaa48100dba386e8a3d93a9ec900e4ccda5cb00f7d4ae0920645f78edf8d04d75b3c703356ac84dda4ac5b602380e31bc7fa98b171c6b44901a45e351957060e1d8155a79f98c40e04c550c063583ec0d3e35cfb7e047618747521fd4eabc3031e3c285e4b803539f80b9e2a39b0f80a514fc01a86421ca78bc7daa08060ae2d1414a8c1410b1c058a72f37445541a75fac14ddd4b7acf9b984301da39b89afa4e571d80cedd96be9b9b93b3d00a1c0350aaceadd0738920370f35cee4b8dd45f0402ea8d3fff4b1bfa1f6dcb6a81186500f22580834ec6c4c3be6a0cf4d5c4b920004a700546fcd9dbc8fbff540509fb0c86778c56dd4578481ef91b6b72704010db017909d7b0bdbaa75fae052b413a78376fdb6f1a5b15da4741a9205f8a06c196ff24b83966ef400e721cdf06c8ed12297e680639e0326446ab30d62e312a0a7eca92239600c1d439ec2b9e0319c300f9822a7fd794a677bc1acaa00fba5cc59cfbc0b6fcf3fa2a88d0a8aeeaf15e781ed3c5f95d1eebb51285a39289cd6f79e81f46606f1329ad3f901011455aad4346e481e841bca29c9721dafc001e011a597bcb02c7dcfa1fb60430894bfd1d212ee3e02c1484ed4caef1e8845ca6010b2454c6cb0ac3734ea20c928d1c310eaa4814e5aa8f9cb60021600012086a218931ecc95da79201d24d80612f28f0ac5c4b035c168adc170c9f75f813d8d40b9ca510b04a9c900457dc20daf2ea8ddd8a02e1d2f3edec8a6e4dd3240112b4f59ef1552607f8e02ad6320bdbf89317db1403adb9f76f9627128b98e010434a9596a5f04bbbc7021fe62e4b95e854bba1809bb5b25dd40fd8d530c079d419c1bb5310cfcd8e05e40b993b983a8645c303ae3ea029f9b40496e180f14f1eec10ce09eec0d135c78d4a2d71ba18606367bf45dcdfd97e304080458dc5c24831047e07074c0315828666bf0403e04f903a4da045b2081c131ae9277256158beb2c08e095161be083ad3305960050113bfff9f84d95fc70070373ad30b8d0497a04b5203f0c535e523bf000a20a468b156e3a7a00209c41e38c927d64ac70318c37c70d079e97202885a3ce6612d1ca7cd24019437e58fb858bdc8060d3686b7203708c0b1c00ab8d66fb95a34dc807612afad0b1e47afc1017406f1a76ff3cdbdf80c0c0c8a824db5d278f49254d38558d5b64032c0cce04d2577ff166024c2816187cae0ea5ccb34013a70d6a89f3039b3f845a60367560bc55ac8ab6f3f6b36f7965754d5ca1803c4c25ff03f65b50068d88d22b94b012fe180ec8bb3b32e20b0e70f1073b9642ee4e7e59200a51aed239ed713bb0065c0e8196ecf7902c15678036e4a0c75139ecbb800858001b800078000380002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11470054548) (instOfNatNat (nat_lit 11470054548))) (@OfNat.ofNat Nat (nat_lit 11471853848) (instOfNatNat (nat_lit 11471853848))) (@OfNat.ofNat Nat (nat_lit 31761783661584759284839212790569776938633690620560120539806696534784335062738100069450364788148436403709869796451582757998450766742770656261845198066083410939828253176337302708803784097141907382086351594528156671267449829207358619583552597957643417957904149516275022446323956497045824876866262529748725714499976900381284235478843252343393176964433861655022193033071319496756958730523147648519391976842932732241018436333431816883117076349155006711288697332818519559416063548198991964855682555374336322353857551652159591485082199391383107723605506087414522304070595578255903443642705409219658426478493758514526850336078266881394709972768482103863996767820903505800662028845992621510180718509753056548411250761781820557105559926772336113940037292276394679002451501667682627602696254485236544650099811608397526203842342313198381375230257113470374412911150696616422962634141625326651094144636941239479107865871643225244176269120218603496764645335881657144181390395042291429279554392987289296707371068072380713843666550315786868576608486221945051715932212587349261860113919457520064678109921171792567581382397506113752005866016488987377535451501171265099449737280197020053069117712363442172094635649636479204887695389084984519873480374750467444865726242160366814037511491658513061590094261606066376155118812061191323453577726990489976005638294545738838518001657807695328774140670081645573375178011775687917938194129575412059714735956928493310379768172356500418670161570904264396641275400483189728487778090109134172333552063600555449483747256095173050580246338680149590723253420566628733471031941320595715362904185310284549354802696464378999892440002764474125414186842194023923127990519753795555154726694780170716806820993119606211913710096515840966078105212559742239722388679114648249513590257047614774638085884431713073432446054765358413084032028614160102447064738772989984035185534879800686902838751174458303972006323895351707668778676303486129752867905343059548431698087107336955293181427051274472808153376084759348822934499233559802519308177503858222340614264896266488265066141246806104806569363759824776067248847005084811908503793162047113122670358751869268141309537993088811297529495632126558556070603568160683174516366957976013351410164498967734062754866746927563185234802491111276434604247242933586944992643010793697883992429537131757208828000790032286853047528326350415429686622312674003440038353441991251333745360101086275398223982417656393627233763344713745649343068824496757805134607508564836026489311805575758515156318549288517342442145513071935702392335648556967167602083168285253590588909303879903275362368692369090583844227423860174739628104511913847995371033774306201444558157635057286059785348203653152673585208555193564982391424136831001617409171945233678547021534494715436471177946725535288503356378305747497667383341028014224545289693049600185810825563604700455744111538700262775523057181191036105048672409921028015026997212173744233544293338806501591260490332318633740504078999468256866878685482511835334197646616403673167900309837247170179998286763648369150184517001382461649909020278578104878549302569817495228935947185092885682681724963348266428905031775004931387312971491758042079462046229916362917495837247519850498) (instOfNatNat (nat_lit 31761783661584759284839212790569776938633690620560120539806696534784335062738100069450364788148436403709869796451582757998450766742770656261845198066083410939828253176337302708803784097141907382086351594528156671267449829207358619583552597957643417957904149516275022446323956497045824876866262529748725714499976900381284235478843252343393176964433861655022193033071319496756958730523147648519391976842932732241018436333431816883117076349155006711288697332818519559416063548198991964855682555374336322353857551652159591485082199391383107723605506087414522304070595578255903443642705409219658426478493758514526850336078266881394709972768482103863996767820903505800662028845992621510180718509753056548411250761781820557105559926772336113940037292276394679002451501667682627602696254485236544650099811608397526203842342313198381375230257113470374412911150696616422962634141625326651094144636941239479107865871643225244176269120218603496764645335881657144181390395042291429279554392987289296707371068072380713843666550315786868576608486221945051715932212587349261860113919457520064678109921171792567581382397506113752005866016488987377535451501171265099449737280197020053069117712363442172094635649636479204887695389084984519873480374750467444865726242160366814037511491658513061590094261606066376155118812061191323453577726990489976005638294545738838518001657807695328774140670081645573375178011775687917938194129575412059714735956928493310379768172356500418670161570904264396641275400483189728487778090109134172333552063600555449483747256095173050580246338680149590723253420566628733471031941320595715362904185310284549354802696464378999892440002764474125414186842194023923127990519753795555154726694780170716806820993119606211913710096515840966078105212559742239722388679114648249513590257047614774638085884431713073432446054765358413084032028614160102447064738772989984035185534879800686902838751174458303972006323895351707668778676303486129752867905343059548431698087107336955293181427051274472808153376084759348822934499233559802519308177503858222340614264896266488265066141246806104806569363759824776067248847005084811908503793162047113122670358751869268141309537993088811297529495632126558556070603568160683174516366957976013351410164498967734062754866746927563185234802491111276434604247242933586944992643010793697883992429537131757208828000790032286853047528326350415429686622312674003440038353441991251333745360101086275398223982417656393627233763344713745649343068824496757805134607508564836026489311805575758515156318549288517342442145513071935702392335648556967167602083168285253590588909303879903275362368692369090583844227423860174739628104511913847995371033774306201444558157635057286059785348203653152673585208555193564982391424136831001617409171945233678547021534494715436471177946725535288503356378305747497667383341028014224545289693049600185810825563604700455744111538700262775523057181191036105048672409921028015026997212173744233544293338806501591260490332318633740504078999468256866878685482511835334197646616403673167900309837247170179998286763648369150184517001382461649909020278578104878549302569817495228935947185092885682681724963348266428905031775004931387312971491758042079462046229916362917495837247519850498)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece342_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece342_q852_oai
