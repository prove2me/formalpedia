-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece119_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:59:18.509518+00:00
-- url     : https://prove2.me/submissions/f9850f59-fd99-4c16-a376-97603b17495c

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
private theorem piece119_q852_oai : Chunk 3805201012 3805577108 :=
  certify 0xc93cf3951b0454e6e954b00c3a028174f522df9f81377befe23a3f8af9e14903e07b4063131aee51a180284eb4689920a416ac502786b20ebb5efcce5269207c176c11451b69a5bf03470e2d5df320a899e8a0790a7dd7acac291ff147000f8c230c87219c1e68a03f05f81b8713f1f7c734b00ca44bf655f44d3bea181773d8dd133eb72840f1c08a5820d10620b656ece9603435e4b3e9be1baf07fcb032236c8c01cc16c81baa58107d990e472c41d06ff9cd0319d3ab695a15ff4b8fa581d2a7afcba31f58ee30c0820d49f2821679a80488e2d51505cd32f1ac901dbf6b800ee5db47fa069a0400b54007441f6ce6e9cda93fd3433340c1508736f79657b4c989605145ba61319c2cfbf859340856be3b50b02ce28e62a680e3ac5f7e1d00572ba632c0610ec4ba7c529f56e1248146665f0cf930bee846c901fae8e03d7a37214c689204a4051519764e7debb2cb0005f53ec14dee2b43a1815ef7305ae4a6f9a5545026bd49654795afec338a04e249f5f2d05c0ae7d47029269652dc9f46e5568a045506c55634ea3b26bd5cf024ec1e6108714fd0c61814a640ab142eb90aad07cd0282cf1744f878bba5323806dea0277448f86dc081747ce24342cec0e0813b3a0143f6aea121931c072e4fbcd65687c18591c8a604ff4b79d98571eabafa7893e5fbbd999998b119a04d5d6bc5a614e760b0406d9f71d6ff16e9ecc5e48133abf233de1158dbba9c5d348a3f9b7e3bb4a680c7d6938a888e61cbd025ef0012fcc6a0286e4d4fced9885210adecc43046aa5146c6c0271d1e83ec2820e5d4ea8131a7e5c8fa1bb7b8ee706d341da6b47f49b63814120351f91fbf43902ae5720a8df8d485c559204a0fc57cd2bc1eecbf02507e2be695e0f765f81287bfbbd8c2876f3f272c0928e8343e69dc60346cf9e04992b494eaef177cf0408a3118a16fa73f47a9166813c68df53856ec19d41019357f4a61a720dd9f80ca900095d96c3c9ec102e471e3bd5f812b8f98a044defc04a5717848f5c702a7462fcb69ad6af3ce381380f47ecf9a97bdbbc50241f0487b78b9f587519204b1dbbb2472c587a989240875f0fe9dc619ccf16e481a0a3b30a7186854e211c0a673da03f97f77f77e0499c0922950bad46123cb025a3572f2b2920dce0292055a7f1aa6f6f12cfa674b01ff6ee6016aeca237aae581143d42a918f2ec373bc902b626ad270811f13eff65814799f10ecef64f9b4072c066ffc2d357220fade669604125075a17e122688371340913d6c5547f3ff08b66481dd4970a7fd6ef196651c08025f8010b7ffdc7ffd9800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3805201012) (instOfNatNat (nat_lit 3805201012))) (@OfNat.ofNat Nat (nat_lit 3805577108) (instOfNatNat (nat_lit 3805577108))) (@OfNat.ofNat Nat (nat_lit 52897758731951829527970815169376172254231027230153276946216295592870886223205667118164565489049123188715572805489190458725600401124783611584257082936081822535652238711584266717462419630563808146800069673187034262000937026221751779789150834388340683415842396737523475500742218418196894681806082817475363322977416603002830632412208778158688155757517628911481801081414465579636907850682123998677294548331304838494222893696552207664934765125704386912181442262125397390171818411418206437531664127729595107649461360114814212553269591450768675728664407149902772399003937164453863931024689046263341202951652222668329682722675164613019554985033242752678840254074672901792166301665007213096436261908537048086035806329449970343018441467932875198925118304315955627030930164825360425392294969065969535403444816344970850499972602563011416413267737016178232317642650026977357284735366385663174948464071469518518913463537141930796966089220558807672206347488870927469234293985850620787007869608324017907735161936564715169782553743039864861280359834056984549217560635621657417883927630307077841658474358511171392494836395870452033115862087467689169651802030372027503221704258378412599807651878105951813922943828935795355755860939390565071976752503074615097590974115198108209645173898566525414008925705567944410207311472907533585229404502061144302664612397122488310798140335463206704340741614358902306821624310711672777596082440534290112044217161333437482278352271453106411442390727138221276084525368139637942674903785138681059255523842354579114412300223877075880582896094113360712084014993460425819964318648999611071521753273927527225015583504070979801456685319966574325348091249681680328834501501278735908149856635532229061332545574029216496476123773459057100884278026119128370331853346838311708663655300194192167460275638366411492029845294905761460652685554905933096406666824575571983393622425040033796559391297195491009478762043804301266461849393753116875551532547017140695666156857435501564681169925024608533678201380237614830567551351472641046899998996459582665719531479842242504934868284297538556906979604578985438185599075268942391975023740772472457223689137892672657688989842963594890869316087754436599550316014799551137325430880350621758330247615891108851506741650313254845109992039274764548177920) (instOfNatNat (nat_lit 52897758731951829527970815169376172254231027230153276946216295592870886223205667118164565489049123188715572805489190458725600401124783611584257082936081822535652238711584266717462419630563808146800069673187034262000937026221751779789150834388340683415842396737523475500742218418196894681806082817475363322977416603002830632412208778158688155757517628911481801081414465579636907850682123998677294548331304838494222893696552207664934765125704386912181442262125397390171818411418206437531664127729595107649461360114814212553269591450768675728664407149902772399003937164453863931024689046263341202951652222668329682722675164613019554985033242752678840254074672901792166301665007213096436261908537048086035806329449970343018441467932875198925118304315955627030930164825360425392294969065969535403444816344970850499972602563011416413267737016178232317642650026977357284735366385663174948464071469518518913463537141930796966089220558807672206347488870927469234293985850620787007869608324017907735161936564715169782553743039864861280359834056984549217560635621657417883927630307077841658474358511171392494836395870452033115862087467689169651802030372027503221704258378412599807651878105951813922943828935795355755860939390565071976752503074615097590974115198108209645173898566525414008925705567944410207311472907533585229404502061144302664612397122488310798140335463206704340741614358902306821624310711672777596082440534290112044217161333437482278352271453106411442390727138221276084525368139637942674903785138681059255523842354579114412300223877075880582896094113360712084014993460425819964318648999611071521753273927527225015583504070979801456685319966574325348091249681680328834501501278735908149856635532229061332545574029216496476123773459057100884278026119128370331853346838311708663655300194192167460275638366411492029845294905761460652685554905933096406666824575571983393622425040033796559391297195491009478762043804301266461849393753116875551532547017140695666156857435501564681169925024608533678201380237614830567551351472641046899998996459582665719531479842242504934868284297538556906979604578985438185599075268942391975023740772472457223689137892672657688989842963594890869316087754436599550316014799551137325430880350621758330247615891108851506741650313254845109992039274764548177920)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece119_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece119_q852_oai
