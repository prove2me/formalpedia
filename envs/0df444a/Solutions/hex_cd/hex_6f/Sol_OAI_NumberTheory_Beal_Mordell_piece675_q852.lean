-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece675_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:48:42.733523+00:00
-- url     : https://prove2.me/submissions/1344ee80-0c41-4ebd-b1d7-28530e56c404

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
private theorem piece675_q852_oai : Chunk 38303254056 38333276356 :=
  certify 0x23cb4d95b749c4d9f70c003053f5163a4455c81f2fa140dbc6e20e2bc502bd991fa74170edb80b265943de0ac6cbafc0cfb6e86230cead8155e480d420147077aac0506024631d64b3197c34b040ae31f084d3b665a16e281e22b196afd9ad015890134f489ce00838a04000c40004c0017c00038b344dd04b3d4715057cb0057f150d496feab051c258063a222cac8d20942fc0ffc199a281b34a145e2803a6da2be55344ea2045000b287a0727e6904ce180b7e94b0d0b4b2adb317cd00797f3d872e4346c1820718f3fc345703233cb140d7a3fb445710ae37606c56338b980e2be4c4c7009e80b83c4d4fb6a007b279920b5dda5975fe797640c0b621aa5f7901a7b0005b0000d0005900009925cb37bd2333f9ec71c00d534a66af46957bbd8e0414da9739a6114f2aa72401e5cf3ce5017d66836281032f34dea3d75af5c1006323a7cd3a955a1158a013e35fcd435e2c8abf00783bfc6fbdb45869ce38052698af5a128eb51bc5006258c6618cafb591ae3807af6a578f4ccdfbbd00ef3cd6fd0f1d931dd8a04ae0f3dbd569ad3750c700a3fcadf31ba07ab7a01e20337eb12b90ed304036032fbf6c63188014614089b519c20408133c02ca63f8c1531365c40015c0001c0014c00008c27f7a804d517b3456cb02835913403985834f4e258011a19b06b4d65a52bfc9018181542e2add7935efdedf1c0cba00457c998e646e0807ff376a36cc39adce51c03ac67ba53213bad7e38e0257c22fd3ab91d9864301163ef3ede63ea678a180746beb5ba5be31ce90c01d4014b58c152bd48b8e065a33ecf4846a636f0403485d95b9a628d221db668035ec086ada5619064e92c039a504e19c5a34c5e8003f7c55504261e7bffc901dd26792407c655d7a00d5cb7988129997b3ef240432736e32fdfac37606e6d6b7a2019682ee3140ba35126e24e81f75386009f15fdf2c2fd4b703ae7b83292630787204496cb57db50390acb74b0312b72a6ab5120507a076cd30cc720a93081f140c44db6c352b080e97e00c75d6d0ae5b7050b9f24037b05ef1a5e3c46dc07863a535ac578a19e47006e05f878c587eaa7a04001440000400133ffff40012bfffec0011bfffdef937e2d3cab75da5430230ed2ca7d4f071f86180573e1b50b4055b6b07c9036863c9309c3c58f7a0210b001ea53b702e403d35ffdb63ace6754bb96065cbbf881623635d8d4cb02cbfc1d5d4210db47a025276615ece156afd7c7036e5db2694cb359572180680d7813870b834d2c5001de5adcbf3f6388dd6cb4aa013071da1591f92d3d8002280003800097fffd80006800048000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 38303254056) (instOfNatNat (nat_lit 38303254056))) (@OfNat.ofNat Nat (nat_lit 38333276356) (instOfNatNat (nat_lit 38333276356))) (@OfNat.ofNat Nat (nat_lit 616622115450157231122070313688517766979163777471766030312300648192547256422378776088273062700686613401987739028373488367263051703165176796386044013953488109438079553515355660225964876506715657294604844618093769100860435544318999431798511163954501316200343050073765728354635110271419849963904401986287168632167421439412990494597888400544214382073810551567725083529200022616681749930259277920249432777194756221055005695106383449346077115817330288219748796546788383598293868822085152098179598047861550713545000183985010935044676500058305946455615991044305344994802896244225055252876079949958832282763053132953793490970880764964168005463718736273644049787415995130476519987382637432821473714939490345303575476366031480257958853513654486633046088432744875288751987180466590734363655401648657271859269433872203319532997481059386694262677569813044418016203477179935100141864113256600566583946036964090761942146833709262500206794619040401806533512559494621783717757144003967351436909383009580201641989669898002583556665120387019800974434884358570295725415043360621262275347713575352211573635756611967077538564386098922724433739781030552813233032171315679789207275410424954595259669225323710088412599905804025800918756436364134536658016982319949207609889116027206640481295341549664882096812935740441737105782456270993900027996166246358564427722137772835855078169679629535189646725408500906038300685291899600134388974645247941580185608130159738202473295791649243387014347902750290742083688485067740330157882461933434483548386445115478343707202061589070712092860346171735928018677741047491486296064225469795383459154562732205121730970500481504986662775977532449563437672931753650945925041521718394612080736868901965295517475746606165159295162178334199940007521524296333769025218531989174098273870397631504698981602731482882152910543003269495645444704279917039295550819687650282777522234140559944280132930591192917683266758738878746490386218606063431927414003891846744044733086310198561801351678025015790339808912156420296417326164782373402763585165176158616708441563572924424164148673432501107693286107810784647660446259329051652700288544833540336541631426200045805931093838396154382044147214132516239469321929229699030301444232962446282507959689391051962334567736493414011142448657327009492657921064969) (instOfNatNat (nat_lit 616622115450157231122070313688517766979163777471766030312300648192547256422378776088273062700686613401987739028373488367263051703165176796386044013953488109438079553515355660225964876506715657294604844618093769100860435544318999431798511163954501316200343050073765728354635110271419849963904401986287168632167421439412990494597888400544214382073810551567725083529200022616681749930259277920249432777194756221055005695106383449346077115817330288219748796546788383598293868822085152098179598047861550713545000183985010935044676500058305946455615991044305344994802896244225055252876079949958832282763053132953793490970880764964168005463718736273644049787415995130476519987382637432821473714939490345303575476366031480257958853513654486633046088432744875288751987180466590734363655401648657271859269433872203319532997481059386694262677569813044418016203477179935100141864113256600566583946036964090761942146833709262500206794619040401806533512559494621783717757144003967351436909383009580201641989669898002583556665120387019800974434884358570295725415043360621262275347713575352211573635756611967077538564386098922724433739781030552813233032171315679789207275410424954595259669225323710088412599905804025800918756436364134536658016982319949207609889116027206640481295341549664882096812935740441737105782456270993900027996166246358564427722137772835855078169679629535189646725408500906038300685291899600134388974645247941580185608130159738202473295791649243387014347902750290742083688485067740330157882461933434483548386445115478343707202061589070712092860346171735928018677741047491486296064225469795383459154562732205121730970500481504986662775977532449563437672931753650945925041521718394612080736868901965295517475746606165159295162178334199940007521524296333769025218531989174098273870397631504698981602731482882152910543003269495645444704279917039295550819687650282777522234140559944280132930591192917683266758738878746490386218606063431927414003891846744044733086310198561801351678025015790339808912156420296417326164782373402763585165176158616708441563572924424164148673432501107693286107810784647660446259329051652700288544833540336541631426200045805931093838396154382044147214132516239469321929229699030301444232962446282507959689391051962334567736493414011142448657327009492657921064969)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece675_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece675_q852_oai
