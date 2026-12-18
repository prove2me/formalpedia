-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece205_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:31:50.655126+00:00
-- url     : https://prove2.me/submissions/e2cda590-60e1-4513-81d3-bc88ad56df83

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
private theorem piece205_q852_oai : Chunk 7540842604 7542667012 :=
  certify 0x2c5eb0f3037dd8574b71c097b4dd64b6789af62b496069250451d56fb08b9c3020c5ded547a593c1bf325815437edb41c7fbb74f6f2c0b5f7c49a2df114b167e66810a5a78960e162c9242f2c0853b837ca7084be91ff960400a440096cdabbc568b93d70d2894b02641e0ec0a4a76f9ae7d9a05b7031ee71c5a59f5040e50c9cef1fc7e17760814026064bdf5de42cc63cd0280b7a7891ebec8fed37a781246d9fc3d8ff7390fc0a773add64d87de3a9764813312450c7cba738921d2c094f9e8e52aef6661878e075759ae14f3541a8e89240801a38013da56a6fcf9b147db9b4966814ac50a4a9b29e052f2dcd026c0b5ffddd6e459f14a9a0515a67a3e5f3038eaac702046a5442b949ebf2d638148e9d33ade932567f2c902084ce47fc17d608928a0534c7b9e5ad49d02f9140b9b5edbb14b2266e0611614347fbb5726ec30277289c99f4a0ee2acd99a04d94cd6a60d26369f040b0cef958e1b61d7c386055112a004e5929600bc7033e1db83dc2e92f2a68a05a80e146f6fb2e7276c7028c9bbf8020a2e87fce381406267ebf023be50245028133a719b14eb3102638180372fa81eb5cadbfb12c09c24106ce36da2305caa680f9b3ca41fa4bee52e7c902892d0bd9ddc7844f9b920443bd74f47ce718d2a9240801af8014dda39085c7e8006ddd9a481d3b4ada673af406ab11c0ab7842659dfacf9ab68e052a44e5db17d6949bfdcb02ccde5f987f4ade961cc9a05a3e5e8a63ed99f7cc4334093534639966b66174b8960574bec31079cffcc31ccb03183d4e999f31dc82c8a05a30b78e2e5fce24b2470389d74ff2fd5f3d26763818adf075d26496eca151c0a88608285d7826aac624802b609801d59f49b450c0b57a94c80f3c54baf12481b44d00b7719a0b51b0c0e173b01384b64ce9e814f30c7d69c55c3d135c90041a125d6d55501ad8203c290932b25e2aaf3040a7fe1030114290f9562811fa08263c1d42fa74102a162cc7c74144d47a0517d0b81fbe25509443023cd44f89788f6b255638168f9ae0a4c60cc8b6ed2c0a864c0dfee80f02ea0810b3406c6d7a1f5f3d02720958d39ea99268a18178e32bf60b4978dc0cb70b6b47df4249928605de728383b7edabfc114080f227dbf121a53a2860485ddb7ee768ba0b3f027fc54f1bd1c03e5e0b920525f0b5a7a6110f830f240ad1ca713f5d2aa5a9be4815c43231bd246a1bd90c0a30915dd6c828a118ba48194d73e3d2bd1775fef1c09ae7cc013c53f96d13248136b656eeb60b9d3bd51c0c26141b3109816c1e811ed00b7e0cad9f40efd2c0a37369bc1f10332f1c4a681847990383ea2ff82991c0801bb8016b7ffd97ffd4800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7540842604) (instOfNatNat (nat_lit 7540842604))) (@OfNat.ofNat Nat (nat_lit 7542667012) (instOfNatNat (nat_lit 7542667012))) (@OfNat.ofNat Nat (nat_lit 19652348405420052885459291271292474330381982692450261228962863901004519818543092449028478288238416998210865772283890284931388344531574409981499499515172913529977915769745954264689514865445724301221152351843188354967603400558338098985740199510299637724209915057269333736161312930173450123455143038955146469570475889383679337573553780232420611601707801707804908789451962574141124361445869404745130529607672844911288809549173335672046330822532247783046702286618803951158520397244270371984903185461712472319904377210218368543210979557902206213961201876906969655682665464097498595112449663633236641820019591098994854541750197160117694998057553869869054563839049843533215482588255976340394680383637726669573015822357247645244063396482524178700183793349264875575188315373286995240318430110552383799864257629806013093347825257180175526897924903070748383728575155947351241547179212849010469962143081002804492012653968106117928457362651048146462894639382899891221791567809277460935725976165219333290741980532721108699195564603857262676466257014386892383215564453771333939038127657925725175285166456777101217871926043515743202425767218976716000265059915774568465060897485518981993989199552028208919576345739056490779555489566037635908711296549400933077084980220531844649233952270794956880583129964065873969560028197758229483985271403742782080605926136336188155698589233230891116484532733402461866050744905077500924557941786860671831297189090258817042941873537403623497363149314553507903900586187312707256423843277132630148593071851524897545422832302977443079281913767840975902390939342150181766399756360718324999140996176798531104963523099759611283289999000380919569218907101252593250835403129915543833693772230873759027437176195984671858705319242279868961944742045288630309847501893630273798049702225231028532035858230773880215139368633266263856078831513884776352314815301322374080786158909299045925770432028704421126963358284117669540637075990695683233745728680386799379081554666211111752756104454711347394913177182262032977907801353773967792508700725309699316620913475932003533697400403407737140646779543609334565376932737243805901263585560967290275881011504169390788198217864468844644854125148342508690821654131522799847403544614255623057812640246996683433760867466589808361539200367276462587008710315000568140443935994569988532558659507826337831832815129853953) (instOfNatNat (nat_lit 19652348405420052885459291271292474330381982692450261228962863901004519818543092449028478288238416998210865772283890284931388344531574409981499499515172913529977915769745954264689514865445724301221152351843188354967603400558338098985740199510299637724209915057269333736161312930173450123455143038955146469570475889383679337573553780232420611601707801707804908789451962574141124361445869404745130529607672844911288809549173335672046330822532247783046702286618803951158520397244270371984903185461712472319904377210218368543210979557902206213961201876906969655682665464097498595112449663633236641820019591098994854541750197160117694998057553869869054563839049843533215482588255976340394680383637726669573015822357247645244063396482524178700183793349264875575188315373286995240318430110552383799864257629806013093347825257180175526897924903070748383728575155947351241547179212849010469962143081002804492012653968106117928457362651048146462894639382899891221791567809277460935725976165219333290741980532721108699195564603857262676466257014386892383215564453771333939038127657925725175285166456777101217871926043515743202425767218976716000265059915774568465060897485518981993989199552028208919576345739056490779555489566037635908711296549400933077084980220531844649233952270794956880583129964065873969560028197758229483985271403742782080605926136336188155698589233230891116484532733402461866050744905077500924557941786860671831297189090258817042941873537403623497363149314553507903900586187312707256423843277132630148593071851524897545422832302977443079281913767840975902390939342150181766399756360718324999140996176798531104963523099759611283289999000380919569218907101252593250835403129915543833693772230873759027437176195984671858705319242279868961944742045288630309847501893630273798049702225231028532035858230773880215139368633266263856078831513884776352314815301322374080786158909299045925770432028704421126963358284117669540637075990695683233745728680386799379081554666211111752756104454711347394913177182262032977907801353773967792508700725309699316620913475932003533697400403407737140646779543609334565376932737243805901263585560967290275881011504169390788198217864468844644854125148342508690821654131522799847403544614255623057812640246996683433760867466589808361539200367276462587008710315000568140443935994569988532558659507826337831832815129853953)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece205_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece205_q852_oai
