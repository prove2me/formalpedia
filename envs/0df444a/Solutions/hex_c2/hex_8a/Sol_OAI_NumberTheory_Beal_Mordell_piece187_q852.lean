-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece187_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:31:05.315487+00:00
-- url     : https://prove2.me/submissions/242441d6-9f70-4b2b-9337-cd4fc61f6974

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
private theorem piece187_q852_oai : Chunk 3821565544 3821873657 :=
  certify 0xb7410de7739948c139c734034f0ca88caab6a95e81033b0f16cd76d8b21452c0ed341892b924aa6e008c05780e80da51445b240ab8c2c89cd64f1b17e01e0f80a58c1700debe52407415656db56e939c80a191fccfdce4affd4f12c072f8626929526d15e81c16384de2f5791c7b51c09bd3c7fd353d529c80f50ff5ed3602e188da24d01d5c1be33924fb1a5f80f92066147caaa946a652c090c563e78ad1b9e27e046998ab79eafbfa67e4701d0a67edf16388ea5f80d5bbc57c9d07b32a2cd2c09cb86eaed43bc3e76060ba8210dc50fc6144f2407547bd2630d3d4dc808cf44640dd907c410f49009e28b729057580e7a040024bffff9e36605e3b90574ecd34b0225727ff6f6aacd59b6b9a0410d75a7af817ab683ecb01c0e7808b3b910e2c6865801de0af2a158b75555c50303aff5c5796e34ea999203a2dcb9da33dacb9c84cb01cdf50d20d9a228911c65811e719642d61b4edf9b32c08b3530845b0366634b59603b0f6393b311293d89f4b023c158fa36810ff6118e5813dbe0494ecbc46f58dc901d7e683e8f8bcd3968c6581c1e5c1f949688db59c501ef21f847f68fb394a092035e091e28aedc6de4f14072635d03118f30d0362804942ff6789c10990ac50273afd57ba65c4f6356380b73e4433d0a0f65daf1c06cbfb901586e153c948e03cb7a0f51d002e796c301a8b1bfb6e4da49e568a0254d68a1dbf5d7eaf71409cd7e20bd2056434c628199cc9d79b0eedcb710c06fe9a250e71fa9c5a8604596376a36080c0c70400092ab53f33b3a1de806267478d951c39ff4103e8f93e18635be15df818c623296b23a0cd2fc0265b1b6a9829128d7e0386e0a7a06e432911cef4f0161d53ad3de7c2587820557f6d95e7b6229ccd6534096cac337b767baa00b396040fa2bb11fccd34ba6db34076c6acb1b52b248d7e050e93884bf99651b0bb4b027348cc4710dcf5228201f7e4503c4477a8284324042da005127aaafc49489603d89dd33cfa600533f00b40b7c05066b8cca6e3807e1f2d12debf5f3763d2c0d8712a1723e8f219e81241a5863362f0075d714d00a4f8ed1bcec90172021f1c81579a3d65274ccb03cfc98ea88f7695401992046f5128f89af72c8612cb017d574d8d3342285d81d3c910a98d1c4e254102d791c415b6311cd7a00f6431fa8594621f58b240938a9b76fa42c57a60807edd22fc776e1e0ec04a8ef7f8af7d363f06a4807daaa5bba1bd3cb676c901c634642e84cb3149f80c3e05aa7be3554ce054901abbccb8fa3fd13c7a0723c5a0cbe07c0ce72c70160fcc2dc20b589a02e3819baa0f1930013065c11c04bd88f531355c3a9e805540869fe4c8f21590c08d5c7ba24286b3b76062f206049afeda109f1408016c80015800128000f800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3821565544) (instOfNatNat (nat_lit 3821565544))) (@OfNat.ofNat Nat (nat_lit 3821873657) (instOfNatNat (nat_lit 3821873657))) (@OfNat.ofNat Nat (nat_lit 9398504650536188924001668955082660059427731655469256506934798895834248100907407027610329127837431243094198587161512521178814541582196623297229360698873688790531637237899197628370274733191384088537828339342596121114162749620096687672206851092043377414130527460923321822419398035529837946211861431134622256066918249799698000325363985879243775203573780150419505021083761559473753605435942317452835346564111341971063678010672080504716308479277486286216431844394605591496548118545615002963868256308189541616093802626829143832023153313283499840848484540492958952328772910348238319811688965985935705689608999937526251591743462725309276170928058117296363396158063308333933150002586192231655825141176918688570359738276849408459783219603638044675676273702394132584362098395703492928439254364826220578485533309904282343043290967995459460549418458404478436543918343531951495487670551605418311071812211937742811992966239501580865442038362955551133757385039532654794238573268784553773433655565755180236008760175503534780611554916398177534304579200756677799214168263489695543600193977115777756635145713814680907823946451790720913441637597171960060330308775598040293812959589028364816158712954208576149841648317029188198945612182937125577456032035033776737638918575525789423571807649417744039735062825948303769409483007060871549326644156463372097512103564021357051876337167387982987917199904934625756194010218671479288861038709734498247636617105222238958678342945431354680185436632757497835429345627984809372097449998109748430877030917666383254128499105652365053432443033528751633219518420368192607250039220079358033565908944491346178852862490820356232104689895640799793670185749595166566949435135865558312158681845638980880118831972825437795350925654348824506538007646114183291771563917326240088096083798365172955940069357662870168756554023626950805925451426750364132097456213722027393281823100127864901930379374434583126607829723607939246986077203298925487898039354799309537113680852316522321758134210103384578545245002880450707775392901188945072938629965285802596810037247311266988868506027811291600989352948151256100556844120028583127095312236327411674071698219446751353009509054269144809030150199526212125273746236806300358603648598516143241503549321446110652479680854892459061441282939755401578970087007248476569543932485768780521793900139077834745451296442995829253846563478797684133930720819536238014575368098911575311160933977262612021248) (instOfNatNat (nat_lit 9398504650536188924001668955082660059427731655469256506934798895834248100907407027610329127837431243094198587161512521178814541582196623297229360698873688790531637237899197628370274733191384088537828339342596121114162749620096687672206851092043377414130527460923321822419398035529837946211861431134622256066918249799698000325363985879243775203573780150419505021083761559473753605435942317452835346564111341971063678010672080504716308479277486286216431844394605591496548118545615002963868256308189541616093802626829143832023153313283499840848484540492958952328772910348238319811688965985935705689608999937526251591743462725309276170928058117296363396158063308333933150002586192231655825141176918688570359738276849408459783219603638044675676273702394132584362098395703492928439254364826220578485533309904282343043290967995459460549418458404478436543918343531951495487670551605418311071812211937742811992966239501580865442038362955551133757385039532654794238573268784553773433655565755180236008760175503534780611554916398177534304579200756677799214168263489695543600193977115777756635145713814680907823946451790720913441637597171960060330308775598040293812959589028364816158712954208576149841648317029188198945612182937125577456032035033776737638918575525789423571807649417744039735062825948303769409483007060871549326644156463372097512103564021357051876337167387982987917199904934625756194010218671479288861038709734498247636617105222238958678342945431354680185436632757497835429345627984809372097449998109748430877030917666383254128499105652365053432443033528751633219518420368192607250039220079358033565908944491346178852862490820356232104689895640799793670185749595166566949435135865558312158681845638980880118831972825437795350925654348824506538007646114183291771563917326240088096083798365172955940069357662870168756554023626950805925451426750364132097456213722027393281823100127864901930379374434583126607829723607939246986077203298925487898039354799309537113680852316522321758134210103384578545245002880450707775392901188945072938629965285802596810037247311266988868506027811291600989352948151256100556844120028583127095312236327411674071698219446751353009509054269144809030150199526212125273746236806300358603648598516143241503549321446110652479680854892459061441282939755401578970087007248476569543932485768780521793900139077834745451296442995829253846563478797684133930720819536238014575368098911575311160933977262612021248)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece187_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece187_q852_oai
