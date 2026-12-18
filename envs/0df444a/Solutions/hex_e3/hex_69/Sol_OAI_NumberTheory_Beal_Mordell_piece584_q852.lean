-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece584_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:45:45.705522+00:00
-- url     : https://prove2.me/submissions/7ad3fb28-babe-4164-afef-20079a7462a3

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
private theorem piece584_q852_oai : Chunk 30069218404 30083642596 :=
  certify 0x4c2a282f454a6adfdf81bf14f5a55608179d145001b69e7ffb12839a178a01ca4eb01ea191dff1040da57c9d3c49afdc27e041caad1327d78640a1fcb033170076ac97b0417a01755cc6f5794197e9e9240df247431098185e47e075858578d6a2aa193040413e7e6be194b66054305407df4f44961514008e0c449d0fcb89c8197a674a2e1b41ad56f1c01fd8c9aa31c8b5a8100048fffff00060fffffe7945dc20bf51059c9d2c0fc28e964f62c09532080edb16482bed12511a51c0ff1dcff7c77124f97e02bee7f442eb7057447f2401c617f52829bdc1d20819443a802a82791f2fc068968e6cfafcdc6d486062226a5ce54312973040d8a6ec3cbcff4a676072235c88c81bdff91040a721ae88d6c87cd760811d49490535b134a2271c0e461e4116a9ba08b7e011e5ed587e6b83c519d2402023bcf98b3defe27e00797ee9f2ec9598a88724019f76a117a89a6f97e007b045c9964b42a23d84b039f32b4db26d380637e9204579047062c072e0b040a9b46eb7f108727b48601df8ce229fe32c613c2a5dc974023083ba613eb3ac75fe01d8e6e58243d8648c7032be5e14f8299ac97f8a01016ac8c0984c8a622b370364018370988a019145c7a6652e83d6ed37ad97d12c0f99ca0ce99cf04da20806ee71bca4dc8a17c0c69c55035feeeec64556869e264feb1b6b86eabe33dcb002a23c585cfeca83df80a2da08fe77a07c1a251c02321ef8552ba8667601e41e070668c913b8fb74f00d7c5e97323659974615e2952ca83a74f64502219e763ab642131d8100060fffff00060ffffe33dc2c0950dda82ec077d369525b063904798e01601b4f4581383afe5140f08de729306ae5d7ea8e025fa5899e8448fb4bf0006386466d4e0f135820061f633fcdea5b37fc9240f1eb4a7d00ee655c7e01b31aa3ffe31a7a591c700d25dc4b735aaaced236580e3a1f305d95d006a584903b566da5693410c1d8067b44a8ab614d7a950c0ea3c0ff866d0dbea386043e984dbaf93b8a1d9173402e9eab16e24a1ca678601659571ff35067a739ac3440fa91871b26c35de8dc611ba8b0eff1f34853400271d305c390d867602b5b9be5bf4edcbec4303272d4b88ac5ceb87a0079aefb92aff3dbf8c30059599519195aa5b7a01da13d75e4a517c1d9a56d3018034a673d94576f9a68d1f55bafc9c3c10010dabb992752062e5acb35bc095e3b0044aed627c656b79e27d4a20500402397d7da8d39800317ffff800317ffff8cf779a23e9b1dc7710960266916ae2ce770e87ec7032e9a6e4f553783a8b6a5811bd04693913d55b8c100e9b58afe6376fbc95238121b0ea8b2981fee2fc080031800208000880000800017ffff8000980007 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 30069218404) (instOfNatNat (nat_lit 30069218404))) (@OfNat.ofNat Nat (nat_lit 30083642596) (instOfNatNat (nat_lit 30083642596))) (@OfNat.ofNat Nat (nat_lit 35373630691431967516044951303440359292377058191937891899864533394526889630681676796937418504327830835689395742611682572459417085137232784142711724672389870378795342086974431945178249330055804102160248238096746956346020368705948808802375717810690326980331958378897065213340687608445438981261767226405993255507497881029032916154667118926563513131577179791156386221392814398794094771087447563709401027273878669906789942538001371847450571905301470529768723546468960913753341105940685663377694585125702137869367440923327733016029208165226913280627131944284214915661585971589370938856964113075252882303910232998206154074019763564760270961430242462348412876595052579941141471431243117448714796627887667698412384674521339117501182607551834282932357562311208904662166029435405781712899429613938939839643231087295978440051499174708794775388923000555215751137975327004009654250830960951531898751650513469462609893984602482843470828035034300769542182682549691023408942005437196426247113793448871983759115117092094189742195635013815906488908428499717162256237527862251413412207305280338661446385862117572252654205177700147685845160949154643316151550928079357775419850153761101530279621030436194501839817450021122044025725007522623557525204242940034296395756107076268027849747469316185856913033283886177157622958238508341499626283830922761819209135984285171069736044586512020362801674105931352057304619384075112209216861300761746265562457583459209852133715022103448809091134292782926670738680963191401308147599418250836253632341057632754188435099461066520390557422214935473859410218908799367964504501307491741299387806133143184499368811405003408240472614529302159763220712662038215643724024684840402982964741644409085580213837803144618094506821274855633008664232132674943219635728458025612826915171201015285996340206848532034592440598787808255642915506583247478549042202196657799127801420438202939964585764820756982649704279281488622964754031259031191795404496765068645755743897172598044577853453606564980238511401792876485164681172834116879980947733156333424102638375454877414726328900974755711691791753165126627380616823947254484436097929686380803521899625810171919214797015087218688167195675362418124280040811768123241323801896124289558192410383811652745241356993063475918704420489131647664078033241310373003729761889327514285362490357001856264884340164082324412242067463) (instOfNatNat (nat_lit 35373630691431967516044951303440359292377058191937891899864533394526889630681676796937418504327830835689395742611682572459417085137232784142711724672389870378795342086974431945178249330055804102160248238096746956346020368705948808802375717810690326980331958378897065213340687608445438981261767226405993255507497881029032916154667118926563513131577179791156386221392814398794094771087447563709401027273878669906789942538001371847450571905301470529768723546468960913753341105940685663377694585125702137869367440923327733016029208165226913280627131944284214915661585971589370938856964113075252882303910232998206154074019763564760270961430242462348412876595052579941141471431243117448714796627887667698412384674521339117501182607551834282932357562311208904662166029435405781712899429613938939839643231087295978440051499174708794775388923000555215751137975327004009654250830960951531898751650513469462609893984602482843470828035034300769542182682549691023408942005437196426247113793448871983759115117092094189742195635013815906488908428499717162256237527862251413412207305280338661446385862117572252654205177700147685845160949154643316151550928079357775419850153761101530279621030436194501839817450021122044025725007522623557525204242940034296395756107076268027849747469316185856913033283886177157622958238508341499626283830922761819209135984285171069736044586512020362801674105931352057304619384075112209216861300761746265562457583459209852133715022103448809091134292782926670738680963191401308147599418250836253632341057632754188435099461066520390557422214935473859410218908799367964504501307491741299387806133143184499368811405003408240472614529302159763220712662038215643724024684840402982964741644409085580213837803144618094506821274855633008664232132674943219635728458025612826915171201015285996340206848532034592440598787808255642915506583247478549042202196657799127801420438202939964585764820756982649704279281488622964754031259031191795404496765068645755743897172598044577853453606564980238511401792876485164681172834116879980947733156333424102638375454877414726328900974755711691791753165126627380616823947254484436097929686380803521899625810171919214797015087218688167195675362418124280040811768123241323801896124289558192410383811652745241356993063475918704420489131647664078033241310373003729761889327514285362490357001856264884340164082324412242067463)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece584_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece584_q852_oai
