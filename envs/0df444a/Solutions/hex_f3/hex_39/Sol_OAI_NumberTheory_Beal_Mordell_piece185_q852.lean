-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece185_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:31:02.829053+00:00
-- url     : https://prove2.me/submissions/ec64beb6-e3ee-418a-9ddc-29d46e023f2f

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
private theorem piece185_q852_oai : Chunk 3820702408 3821053288 :=
  certify 0xb3e1918bd8701bff3f01ab73372ab053381e869206313965a22f34e4084c701a72657f5360bfdb3a63806fd72c7fe96d6ce8c1009add6f780938cd35f80e046fa5cc032c6be30c08b3cc01abf141f4ab8606cc56395d00e116db0406af7c10da54e42b658601005950489ae5997bf01846b74b7257e7079f815135a3cd3cbbaa82191c04a905a0ea285d9d37e00f7069b20134df86bf01ce97ddddfe6fa4e7a075bc80a71dbc9b6fdcc70180b1567e419c52e9f81e3a9b95793d8db80471c0e6a8f7f632656b6e05c988bc62f55a0a35cc700a41c51e7421cd5b8067186df7379a82c3c1022f3369b844bda19d80e3e876ca7d630c935c50289d4381386bea3720494968032482a16bd9c70048a4d6957f25dbdc725d8cb20602890549079aad3f9ba4b216b2f1c9d5b8602a01de5fa6840c3702004c9fffff158f15b260d344eb03e58103286f5c5614dbdfb814d007bc1905b134eee2d76381ce2354435c7e4967745024d24229aed2bb7bdfec9a0382fd3a279a637c69c302467c6aea54f31b064ef9a0457a96f275d45f87f6fd340932cc8659bd64c13248e032c232d51038d3a7cc3021cec522a7cfa0321de19a0015f78a08e09b7b56b470339e8b4d61b38b04d199203de5643f76d0213716524073de2d5cb6568389bd09604c52a70693c3cebfc5b4b02e5bc0d8f351a49a63292056bb8d643dadd4c4ed1403d668f97914dbe39e81d35f5316c5e59addb4502aa87153d3f5aeeb592920101bfe32da964b656b140013fadb6a6bdf57f9a28106667304b135580f211c0200fde51f75904f6a0804d78dea2414c42e93f1c08831def0cd64f40153a481fda2b150eeb6220cb0c0dd11b0daa1b8f3f8ba281325db69e6292727fec501bc08e952fcaa9d02a29207ef2261b5d65e9dc8514088ed422694738ad629e4804da857c1bdf6fabf50c038bc1a209045bce9662810615b38ab5d07f28651c08dfcdc227dba11c0c22807a86c565642496e5b4501cd90755cf91f05b5ba380f047cc0df5364115bb1c01f868d25ac892e2e7e07b351c9e9bd301bbb04080177800d38000f8000c800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3820702408) (instOfNatNat (nat_lit 3820702408))) (@OfNat.ofNat Nat (nat_lit 3821053288) (instOfNatNat (nat_lit 3821053288))) (@OfNat.ofNat Nat (nat_lit 1791920198202876315951044751302141897168370014028056076047759613839072413089384729054831818621980366281534066586646495575241503310725298394530930311227535122227921542084358950060106336773250217727767393118137868836140422402268993075739465274855384832341079761883038452782848623930526225963042434014751577842169047797369371454588716912545843229189689428755205136791825412200718745522463489477789003862372912511538738611155120570706055212122459633961972176443310988401192917789953477810635904365963364335413203267410443753161914892696965678841841069682531224293543679804507570817252714634763471458633487833508933400406973482399123020540854809416579890948392850951325083778296496919125213369357977985445472225703800337100458408413225732584027031911456551192888200333773369991392543865480781945888301307142158503792254318185095502916263584474992266672392299858355262716286725086865665799788385843922854621910267638369920217399606402779559209019786319412152411987807670268757401457103318183476119683013539055802158237858990309521599735027763205636879085068861562894926399057141333524375087992644488190885451228814518682686271761702759708069250986496530487944680483075026789554548130737442390933400809504590995294117775483440431306969120253610094700711264831019992260651216006262325817011789635844730305526994146836906645761453959463072244506964902020687883809254980431388815446163973998481934920465245491501745894535747926395288275933170711198218527905150467103272610542912065086734601419977826517739769696129361133625716159360195340746579935030292576898714784910620874712677280651144400715417486023136305960896593000947517277735656302015561742009935302809799654398849872972218827801566383251035909470480646489087814072578503027383835531114604587185596325437611651619459233466387996045508123944860004931259817904434913587851075185008865948785148925965538970713934467412468957184) (instOfNatNat (nat_lit 1791920198202876315951044751302141897168370014028056076047759613839072413089384729054831818621980366281534066586646495575241503310725298394530930311227535122227921542084358950060106336773250217727767393118137868836140422402268993075739465274855384832341079761883038452782848623930526225963042434014751577842169047797369371454588716912545843229189689428755205136791825412200718745522463489477789003862372912511538738611155120570706055212122459633961972176443310988401192917789953477810635904365963364335413203267410443753161914892696965678841841069682531224293543679804507570817252714634763471458633487833508933400406973482399123020540854809416579890948392850951325083778296496919125213369357977985445472225703800337100458408413225732584027031911456551192888200333773369991392543865480781945888301307142158503792254318185095502916263584474992266672392299858355262716286725086865665799788385843922854621910267638369920217399606402779559209019786319412152411987807670268757401457103318183476119683013539055802158237858990309521599735027763205636879085068861562894926399057141333524375087992644488190885451228814518682686271761702759708069250986496530487944680483075026789554548130737442390933400809504590995294117775483440431306969120253610094700711264831019992260651216006262325817011789635844730305526994146836906645761453959463072244506964902020687883809254980431388815446163973998481934920465245491501745894535747926395288275933170711198218527905150467103272610542912065086734601419977826517739769696129361133625716159360195340746579935030292576898714784910620874712677280651144400715417486023136305960896593000947517277735656302015561742009935302809799654398849872972218827801566383251035909470480646489087814072578503027383835531114604587185596325437611651619459233466387996045508123944860004931259817904434913587851075185008865948785148925965538970713934467412468957184)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece185_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece185_q852_oai
