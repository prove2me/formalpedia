-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece614_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:46:44.677099+00:00
-- url     : https://prove2.me/submissions/9c758c70-d101-4fa0-be4c-0ee18f992320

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
private theorem piece614_q852_oai : Chunk 30970463028 30987168472 :=
  certify 0xc000c4000b40021c000a0f78320b60b8354638ccb01475f34b7e633a7848202a18570b176b290fe144b0273b148a9f131e4d37d920101bfe32d39179824bc70233339825200444fc86380563f8277da1be2627f490392edb4f23ebd381261816fe6e11330f67e67bc501823e606fc14656992180132b8d860f3f2a4c8c50008d138cafc055288618097068d1cdf9209b9012eeffa8b56d1146382050e6a2146480d7a2bf003a8458c2fc2c6118af79a014268945c57e4243d04094952610360260ecd649606592ac8dcdb3e4bcd0402b59ca4def87c73de80017462cb878d2fbc83c9024485938df9307dec78a019afe07ddfa8dc2e4023bf0269350b7ada018e00ff39ac469ba0a0ad83240fdc0dd28b42b0af7603382ba1f1d3364e24d470371313a6202e257dd818a78a0e3ccea68b5f0c09d85e199fd63fda80b8612ef473fc8f7f4c500c5264f0091b7cc542e3807b8cef18c5251555fe69177dd0085a7bec165127b71fa830017f0447453a86820e181cc1128ae763f8519c1005a918e162eaf89832f3abaa00289e9725d3f8c6e3d0bb0a449b6a107e718606cef3ea1c082feda6a4acf00db27b3d98c39f73b618019a6a402396b88fd6470c95c00dcb418a7d48dd1c7b0008300023000810001ec15ed6b64e12f42bff64d02a9c4d311bb189ff329920343ad31b265f6ba235c70164ea7fcb70ae4a116f9201f87e62e30d9a9c106c701b2e6c895cc51fbd2e180422c93653b64d29bc101947f16e20d8cb98f37e580f1ed539a79d9c8f6a4500f95ea48d4636639b5fe5805fe7126067c7e7aec00972a2fa0a9c0b9f41248036fe5693544c93661f1c041bca358c9b394fa20811b0099e0970ebc0f1807dd34260d0c543ee6811ac88b6740007a1eb0c017808787a4b2773e4628049aeddf3bedae560fc0223f375d8dfbe57b2024805decfe83383446ac4100d9609b64a255c9efb3e0b2b8096870f2abf5f9b4e095ca1ce19680b17221803f48417f01d17d62fc08003e8000d8003c8000b24ff0508ed1cf0a8db09602aa77d0b8f587f550e8cb03283fffd769bd26a01f3b8473608005df44724070ca05fd8760d5a80d5ef00cca1e74a94cc5035b7a12210a2bb5a58201e927583478bc2ba9a714f00d12b71837655a83b820601d31887224fda5663240fc53a54cf62a45e760094d40e1a9a4e72e403d4f34be6f6c92b670bf9e0094d40e1a9a4e72e3d34cf88f9a203658dbb996065f5b1e10df80660bf0130a06fb6b0268eff7b2ee313d24111aed120a02e580b40f306b4bee051bd007e8c7d5b57c05b0431f63aa01b01602c6fadb5fbaf4c3eebca665a62b3b6fda7805c5d1b967a82bb48003a8000880037800308000e8000580007800058000980007 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 30970463028) (instOfNatNat (nat_lit 30970463028))) (@OfNat.ofNat Nat (nat_lit 30987168472) (instOfNatNat (nat_lit 30987168472))) (@OfNat.ofNat Nat (nat_lit 7065023610770937379191519642168132079015146295503700396476568095294409608943190156301685197742886451233200400592640575631416540492298608662715067917491582734733982170376803070882320555538438877419408813703748181764676703655749199857543084201856498220343732610560791360982147871468688361042705243214299351771738669578436149258063075187647132732322982439915538880341872550400993424628667605834267831746371093786611632271093852211320473973007345194903939873202917369118874752370954061653726270943424632914410848037151767268197392762768761273254921678260442597016386990166512945346224421905339167438830943705541678448904822308964487422784329991076749390388611535505505308799245481254087894271065517909346521629439674439132157135156245812041938658442882155477255272714918474416323117488998988483856599323013030216259664506185009582389825308994792950202286355459992109007485135713168312695780815345043456959747457321382622475972384395169864945408047386720050328080063268812690410378090895117795900045111748152201241175603551498128966339263184034495228994969545569246456946908565416372706342674123555857973467398041054491636485178073197451612491063695762986664165474786662162618229933168256964219893376802379150247747725274397669998099154415579407148102682958364119340436023717933278418899193322019722850504269981120965568354798890508712855854862288601896005293592368630790145418200495341365370647701443581731549015568586228255269462121295650057969429440561710792050702104257465731447553151824286947320654422889635256800026888449407383845732508511656005461329939461725220090220365001382480788810053402369477305780006446700094401314364896799674622608006247641819507648742145018989362054242165132323760953051239502887678466804195972512612688010144544566967781231347209184787047282212921086350590442283656752443200972666987082580057270208275130466514481773246077186564213342774604977664798586730107896312602667515615051249476295516046011921066682882779690516743962560022816403408767925027137643418286601785367474094798845001103609573777921728439952628319471522459265571369548961601349493146720684721234741304438709222545114531302136345967610248786489805547062586979206820266762232047528666114567953142157498100132044974661940049544990404707613570971658013844778136748379156408052088429556680413115822484020016974051533945685679464564335987172965492808442101421880933018980244094859584391484599173127) (instOfNatNat (nat_lit 7065023610770937379191519642168132079015146295503700396476568095294409608943190156301685197742886451233200400592640575631416540492298608662715067917491582734733982170376803070882320555538438877419408813703748181764676703655749199857543084201856498220343732610560791360982147871468688361042705243214299351771738669578436149258063075187647132732322982439915538880341872550400993424628667605834267831746371093786611632271093852211320473973007345194903939873202917369118874752370954061653726270943424632914410848037151767268197392762768761273254921678260442597016386990166512945346224421905339167438830943705541678448904822308964487422784329991076749390388611535505505308799245481254087894271065517909346521629439674439132157135156245812041938658442882155477255272714918474416323117488998988483856599323013030216259664506185009582389825308994792950202286355459992109007485135713168312695780815345043456959747457321382622475972384395169864945408047386720050328080063268812690410378090895117795900045111748152201241175603551498128966339263184034495228994969545569246456946908565416372706342674123555857973467398041054491636485178073197451612491063695762986664165474786662162618229933168256964219893376802379150247747725274397669998099154415579407148102682958364119340436023717933278418899193322019722850504269981120965568354798890508712855854862288601896005293592368630790145418200495341365370647701443581731549015568586228255269462121295650057969429440561710792050702104257465731447553151824286947320654422889635256800026888449407383845732508511656005461329939461725220090220365001382480788810053402369477305780006446700094401314364896799674622608006247641819507648742145018989362054242165132323760953051239502887678466804195972512612688010144544566967781231347209184787047282212921086350590442283656752443200972666987082580057270208275130466514481773246077186564213342774604977664798586730107896312602667515615051249476295516046011921066682882779690516743962560022816403408767925027137643418286601785367474094798845001103609573777921728439952628319471522459265571369548961601349493146720684721234741304438709222545114531302136345967610248786489805547062586979206820266762232047528666114567953142157498100132044974661940049544990404707613570971658013844778136748379156408052088429556680413115822484020016974051533945685679464564335987172965492808442101421880933018980244094859584391484599173127)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece614_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece614_q852_oai
