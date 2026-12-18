-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece175_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:49.854361+00:00
-- url     : https://prove2.me/submissions/5d27de6a-7b9b-49de-afcd-5e7a46f78eff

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
private theorem piece175_q852_oai : Chunk 3818249500 3818333276 :=
  certify 0x38311ee3291254181dc50012e6564df31753c9f80450c2bc03969c8b62c501f0ca05fc1a516172047bb550e1fc7bfc88f47008ae9bba7dad3257ca180ddd5755836b02cfedd1c01d3026cb5d87d88ea860391db6e1b49f66a42cc701caaca435eeae81c7a180eaf780667beb654fec5030ae4c44d3747f4c32181f022976f784858cec095b7a122631e5f1c6080f596a071ea81bfbcd0c02c4c8fdf2362e46e0467e68c3fff30eceb39d34087f3dda0549dfa08e080c7ef22e56e782d269f74d02314da0fc7155f167a0146e9bad04a8cd99471407ab0ebd191a25c997e048074c621ee5acce98d2409f14e9539ac94d717e039371ef9c8b88ed6f40cbd3fbe00a9ee66078b5cdd8c0d312448fc700579b55fbb88af59d8152541365be164c127d1c0a01e4b596949aa6e02fd903adfb299de70d1403717bd5a2a5e126e04717d435b627ba6c39c7038e9524e9980636a050225e395fa26cd7ad140578a6156545c95441aaab2ac816f9a7b9c88efa738f84a6a0730ba3636a0271a2ca38cc75dc4b8abfad5b004a6a0730ba36369fb5a8a746ada704293439340b56751c9c9ffdfd96080a4814cc7624aca1816d274c0e3f1326c385721a793aec4bef7c66c5141352c091df8e8fd9901c9ea081092d1f8f5f54bc05a67c47cd48750a2a1e4814beb63c353825e4afc0706022ace5b88d3684d3912ab0a21d5b5afede28e00aea27cc6d2aac40490575f46b9cd47b356e9e00c9ad7c0bc8acc390cc7a59f528c9605fbfa6810d9de35bf49293390131602b87798278c7143fa980e872e99e0f5f9913cf8cd01299835f0766fd3118ab818db26618a49bbc67387a335a32fe2c529603b40f306db4099b6bf007e8c7d5b57f0e0bfca199aa01b01602c058eb3ee3d164a616c7ef7a724379f9e07e6aee618842b34625052e99e6a18ed33e9607303449fe3d530f73f0085dcf26eae550be7d9a9a0534c391ef095fb36ed086edf617612a6a6eeaa781bcf28f04afb2cc5b7390fc9dbe83d416181015cee6156b64f6efc0292032341bc96807ee39e3221f0fe97073cd016473ae7a5c15985d255c3a7664a0f463f240930c1c13e7598332e080670980fd0a1b009a264b5d500b4025e6afb94de71e126414a6e3c0691677d7cf032b490a28e10061a0a1e87c3ccc178e803c700c8885e8eb497cd5ab5cfffe269887d4d34058dce2ba6f39bb4ea860651d3bdaa696d693b00dc1870cc29a877a3805aeaa03ad6889daa689736e49c75cf1636294161f3a580b36827c6b152cc8b08b844d2ba04f320a92061d499665492b80122800118000680004800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3818249500) (instOfNatNat (nat_lit 3818249500))) (@OfNat.ofNat Nat (nat_lit 3818333276) (instOfNatNat (nat_lit 3818333276))) (@OfNat.ofNat Nat (nat_lit 968011585435336731660312916271934453700507533577544130648358292139183566943299745392336497720927345605840498290198021324525019711870793821936231478047186440626625879266939363370066626308104918433373780526760426814719358296610412275648209584177479718639683930915429103251134876208021173533489919265601515581738587633865645925303973926885824460554248919385438372344732567605253608919863008656914103784792958138038700565081096183322292460957999095864081363813670937141599089415340675071773320930063172138497969225885691372179705836728096268461631192788112011125698326966924969578133121725189802957363070006455729543298097459937993330651795820376060786292431370969406379840394551153697982129789409411310081690290280330394975759651377502187053364764177298573657447849754407640557810155916415066572120685553950405848301962292680192077030652876938551333576172844577605147185408112556498699448482585320629846007462909054336510846317483446558847456648145169617360355738384344045599799150663504030355141625363794205431770218101223133709558431055453895267867343953618743069942049472407702014460974257612402484893376216590878399483135323064869269609391364513229543156299259042337255146982632562921198594987014627311001094907043659110539539714564883274630838333682774289734986133002071990912189108830335654056340977559438272292122699410998402397881813502244743663233427374247471993102404673181775807614176143438065840736762507520124214576663565876976813647680759925442226848654040596363821889353009141059765880576058358385878454124093100918693268361958984622152423347941370576460676606787607747757979675301465044050909876485886258999424536832141876825292468768028267837845790881705427954913854404117418329668129571361710251262971726486670505212885537377733560149009836052369540856364496211373782289117369950362185140161498972136788830057794190408131117815000220434030667318739363570176196921070137846831409091833120247130511971430851756512532370719252449498946745674271337583017182783207638534241472297345828963743346161074160610408432980700656494434181429105553691606436452462403316746969323863169610361894418148308293281927380279531705256735686647071877119961965323837658649407853382557537635172615632603910633501265397040840230538040841751825669340235422172510241408412128521477906720904436284165455872) (instOfNatNat (nat_lit 968011585435336731660312916271934453700507533577544130648358292139183566943299745392336497720927345605840498290198021324525019711870793821936231478047186440626625879266939363370066626308104918433373780526760426814719358296610412275648209584177479718639683930915429103251134876208021173533489919265601515581738587633865645925303973926885824460554248919385438372344732567605253608919863008656914103784792958138038700565081096183322292460957999095864081363813670937141599089415340675071773320930063172138497969225885691372179705836728096268461631192788112011125698326966924969578133121725189802957363070006455729543298097459937993330651795820376060786292431370969406379840394551153697982129789409411310081690290280330394975759651377502187053364764177298573657447849754407640557810155916415066572120685553950405848301962292680192077030652876938551333576172844577605147185408112556498699448482585320629846007462909054336510846317483446558847456648145169617360355738384344045599799150663504030355141625363794205431770218101223133709558431055453895267867343953618743069942049472407702014460974257612402484893376216590878399483135323064869269609391364513229543156299259042337255146982632562921198594987014627311001094907043659110539539714564883274630838333682774289734986133002071990912189108830335654056340977559438272292122699410998402397881813502244743663233427374247471993102404673181775807614176143438065840736762507520124214576663565876976813647680759925442226848654040596363821889353009141059765880576058358385878454124093100918693268361958984622152423347941370576460676606787607747757979675301465044050909876485886258999424536832141876825292468768028267837845790881705427954913854404117418329668129571361710251262971726486670505212885537377733560149009836052369540856364496211373782289117369950362185140161498972136788830057794190408131117815000220434030667318739363570176196921070137846831409091833120247130511971430851756512532370719252449498946745674271337583017182783207638534241472297345828963743346161074160610408432980700656494434181429105553691606436452462403316746969323863169610361894418148308293281927380279531705256735686647071877119961965323837658649407853382557537635172615632603910633501265397040840230538040841751825669340235422172510241408412128521477906720904436284165455872)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece175_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece175_q852_oai
