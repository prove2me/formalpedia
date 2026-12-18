-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece687_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:48:57.238847+00:00
-- url     : https://prove2.me/submissions/24a574b5-029a-4c6d-814f-f7c6bf04b199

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
private theorem piece687_q852_oai : Chunk 38774573840 38795600552 :=
  certify 0x9e318e889cfa13bfbf036e41eb703f1f103382040014c000e1194b6746ad340ae0094b0106fdb251fca4e29a0e258075254bad9940bde69032c060a4e72de0d9f210a860059650383122e9b98fc700c3f8875f3066fc5d2181cf5bae8ab58f666d90c0e0a1b1f2446c1b9428606089f5254fdbbf665040c797bfeba613888d62826816c79410368499b00fc01fdee048cd2966549cd960772c68604c8b3c12f400ce4d6a4ec4b0b2531a960191c82bf34e326a4f408003d80019570dc5fe670497678f4e68042860e909602b29921c9012f1800bbc44422ef08a028208f1e4d621f20df4700765a10c43876af6ff8a01cad5b0145e283bbbf008bbefc16e9a278016319a0400d1c99d55ac79ebf00bedef7f221634b881299a00db310d1d82d23283f02ac061426815ab5d7a006c1d5dba07fcfc7bf00ab0864c316d0db0d1d92005facbd4ae25d8afeb52408003c800170e394b8f81d547277e3960727ffb9ae4cb6ac40a7240e4aaa253f1249007928e01d831d1c3b6df79fc347003b21c8f565472b7ee18193ef394b04758f9bdd14d02f5eb428849a73cd67b6580617ca1bd0f7d84e8c100c834cbed18d9c17d21804eae5780a97b4d3e0d1c03fd8c27243d7f749a1e480a0c08003a8001448e84e0618d5fe7ede2802f80ba338892dfc0fc0aa805510f13a85157e00e087ad0b0aa5231b67240e0aa6adf3e3dc31c810007300025a0ad38000b2f5f68cd52c01f4f6afdb524085e84c96059ecd5dd4f1e2231d74700a9df87299883a6b6786580a92e3970377c91c5f31c01c0638f3231afbdc7e0040f8d41e4f803483f032bdbc9edb90e852e88a00a3435e51ada33d5151401a09f32e5154cc3b3860344d61cde2302fceb04037526f4d7158c12295209e01dc52bea5d0189e810402122fa413e9a470f9352680c619319b9128ec6efc001a8bd2b06625aeb8f296063635d8d4f3cba09314700af7bc930ea862825f8143543c97dde2c090fc034f3b5cdc350c7c5fa64806bf3aa4048eee827b45003426ac783254169d805025d541a7ca8e71cd1c012ff4b0ab3d8b9b0222803ed0a044405f099831bf455007f7b1da2f151869f3e0cf7a76ba276cc6a253408420ff5f565bc1a4608027f0b9375bb0afcccd44b55c041bc879c3834506de11c32e9d76b0908da2f4b00660921ea80ef07c28201f052855f31d380443cf36d64036966a39f884c59c770006f0002057d6c7a4bd96de707972c038566973b523aee5d88e009af53fc05e2fc7df04030558ff324aa26dabe596068c6781b079542912f14021c63f85ee7a383e1ad9600e0f8448aeef3b19bf03fe8b23bb3582e581a18005232707c6d001ebd00e11e4805d495d5647624c6b81d5707868a361b0e2000d60003480322154931e2d70a5e5817b61dc807c7d2e6892490213fe783dd3bc623ca8a01e5f87caf1c763cfedc70065fa527c4db9b987a068f2abd90ec813dab040800328001a800118000880009800078000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 38774573840) (instOfNatNat (nat_lit 38774573840))) (@OfNat.ofNat Nat (nat_lit 38795600552) (instOfNatNat (nat_lit 38795600552))) (@OfNat.ofNat Nat (nat_lit 467209339583896615183483048146118448467854185895974216358914614761187327757420023399810687058327789045566948896614577050394725051284885276783493222207735433190444964294640687046368824082447034535513515498592198988117216874316056103753934933761209441828729312030071697809621110566113753128154504822231257541561476073841343162677545769358120313045644926222384191279710556855603792297918314576101112660309674545240612615772192267398082385513135266719309185604167422413247350676725050731816651550924201017007591798427753083911601236638386546672887353821683981359078440862301720445292164698729268094970414269251921706272648360457007420448864765687496833550272240424170386529689291521270379610037124461966398166834292430158220704513897393254770301541053085677256369473776122279206389200865271954337552679432684625635282513768188421184356996029529150157390348097967239826871311104119751923223213281236451531224704800916948108921096356057766574665603391008405872630013249981737487200131788180309639040421023468046945567374376007298335471145772303136962873476693376644848631030548068136574529126127385589030209482493188888294452121064279959818832135783147650109854519305702322295434439019969627983077004010737627355922070643441620961809623416841242887881043759193624560092379810485622658538596328380378491282160329576358456168914020075788816590141264543997217932501559720556141751319907788588982718632302194046884289173926094820810396945770667120408317858692356825163915448275735190679146922551992955113043308960208978405462210381488772007065997822214544527984740970411336448243208498097341536910027746183480320443585925625156385242135065355175967741039009251760145116611138884102463718816374578142329268355229639130702736573929400440539903675014604559864839768602860649928499477433541746027859088723302829916635939932488065551186611552928978997629531243255782919863428712902163076638139174655506200654230501224382028921827060149701942090187066619297032493633145010191040390514995255810333758735405480340664208902435552703622727486038288117224752104904274356099668769783076084186326555781869289772193300859355038002782689569269755047659853120574016262024502780105728037915127570635231947627928805529077447091637491802096322300946160353575829735552099690340518239045401621580946454608770389815244409006405593485325415564011473693731461278676294652502703775663496874443595431226209960925069075470482234731258731859605089466288748287104128932779065946256577127863239325424612377692977626680768402363996386922690667439065648613595879558951869125158584273607812655462174699674620670051192628479695264289390601) (instOfNatNat (nat_lit 467209339583896615183483048146118448467854185895974216358914614761187327757420023399810687058327789045566948896614577050394725051284885276783493222207735433190444964294640687046368824082447034535513515498592198988117216874316056103753934933761209441828729312030071697809621110566113753128154504822231257541561476073841343162677545769358120313045644926222384191279710556855603792297918314576101112660309674545240612615772192267398082385513135266719309185604167422413247350676725050731816651550924201017007591798427753083911601236638386546672887353821683981359078440862301720445292164698729268094970414269251921706272648360457007420448864765687496833550272240424170386529689291521270379610037124461966398166834292430158220704513897393254770301541053085677256369473776122279206389200865271954337552679432684625635282513768188421184356996029529150157390348097967239826871311104119751923223213281236451531224704800916948108921096356057766574665603391008405872630013249981737487200131788180309639040421023468046945567374376007298335471145772303136962873476693376644848631030548068136574529126127385589030209482493188888294452121064279959818832135783147650109854519305702322295434439019969627983077004010737627355922070643441620961809623416841242887881043759193624560092379810485622658538596328380378491282160329576358456168914020075788816590141264543997217932501559720556141751319907788588982718632302194046884289173926094820810396945770667120408317858692356825163915448275735190679146922551992955113043308960208978405462210381488772007065997822214544527984740970411336448243208498097341536910027746183480320443585925625156385242135065355175967741039009251760145116611138884102463718816374578142329268355229639130702736573929400440539903675014604559864839768602860649928499477433541746027859088723302829916635939932488065551186611552928978997629531243255782919863428712902163076638139174655506200654230501224382028921827060149701942090187066619297032493633145010191040390514995255810333758735405480340664208902435552703622727486038288117224752104904274356099668769783076084186326555781869289772193300859355038002782689569269755047659853120574016262024502780105728037915127570635231947627928805529077447091637491802096322300946160353575829735552099690340518239045401621580946454608770389815244409006405593485325415564011473693731461278676294652502703775663496874443595431226209960925069075470482234731258731859605089466288748287104128932779065946256577127863239325424612377692977626680768402363996386922690667439065648613595879558951869125158584273607812655462174699674620670051192628479695264289390601)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece687_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece687_q852_oai
