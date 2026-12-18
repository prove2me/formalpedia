-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece147_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:39.955462+00:00
-- url     : https://prove2.me/submissions/b9e4dbdc-79a1-4380-b8bd-b6ac3a609bba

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
private theorem piece147_q852_oai : Chunk 3812854288 3813146664 :=
  certify 0x63fc7e35e7fc7da97a04f6f95d75db28c16f703ed3ba64d6e8d1cb2c7e5acf53d8b723a5b5be9f520a391c0227a22fe7cd8186df6402aecbd3f7e684d91408c5a507e0c09d56760661e2d99b8824ed474301170925ae7856a5b80c74eafa43c6779023f1c0db4f26c71bdff0576003d41070516c5cadcbc7029fba799756987361f8146fc1beeaaefbaeaa10c1d5bfcd3226c61a2c73dd2fdd4cebaf1d17fcfb46e83b414c0513bbda75fa9565d3a69e5813d22a833004cb026213a2cffa415345f81545bcbffe0fcc4389040f75f387e8e3eec7e4f4f19cac625233e1dee787d9d560d5023fb991e10168669d44e726f7b166c100103cb037e9b078cab9d89c9f81b9145742dfc98fc939c90302fd191abc2be66b820179ee420a86719dd9accb020bb71b31d7f03972039c010cab5855e2747793406806bd88c9a0988d7e03a8a266bc79214b6f9313400f014c9f45c0b9f9e81360db9ebcfa167a30107d1ab26609558e0982573f1b35b229a069dbe9b3fb7777544084fa4ab649b791a7b0008cfffff137737c8545aba84b872c098376f50a7ac44610bd6680ff7c02146f6497b6e4d2c01729a96eaf4bcc1ec4a4810ad325b026cee3182254d0178172e42305f7f3f6a920459f36853f0b18e37d52407c7895e4a3d61e87e819602b8525cf6e593bad25470323839e49e9f695e4689204b9b125233707909cff4b004b4a8ffbe2f8ea30618199ecd07b3efac218b51c0285ff3ab16a9edeb868e0486a9d222c5080d17fc70302935d3e522c12264a38119a27589db6f5400531c06df7cdefe81949362860435b0b945687876198c701fd9198e6b0c5aa09a292036ebddfc98fd7f285c3022db2e24ea061e989f8003b53d61867057e310c08ff5ce8fa78a628e7e0343ae8f9f10c1268dc302cbdeb57ba99fba93e180f9543b3e2c842ab3d016ad3475f53f519d9f815f0905e9c9e6b1b650c08997d1b7f4d2de1158604715637479083ca4504071ca2b9adbfe2f2d1cfa68164962464d3e6b921c102eb26c353db91d7f721a581a2b8cd0e5a79f3d3d039851981fec08b8a8489206225eb181c4ecd67bf0101023b8871c7b7e92e92022de8fcffea9fdccf40a7f65d89ed28e004c38e00b3d0507c52f99a3b023d3dc67f558e314a8203eee7d39c46cede13f023489ccc2d03ec12ba8a0510431499fc30c04f408e7424778a2bd0b7578e043400f5f247f6263b007127bccba4970be7a05ed93afda476e93702fac7457f05caa768dbf9a03b92899edb8da49d8c3017e36b3097ffa00732a994aa06ffbc5a555b4f0b6f191b24c92d88bc6c928a06be7a92cdbf7cc8d3f01b5094fc7df18225b4eb6a20573e8e1c74f4bf36f2536214601a86e359ed2581237f5f4685409297c1017da7178031f2043803a26981333568f4c3a6b8db98018d800777fff57fff2800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3812854288) (instOfNatNat (nat_lit 3812854288))) (@OfNat.ofNat Nat (nat_lit 3813146664) (instOfNatNat (nat_lit 3813146664))) (@OfNat.ofNat Nat (nat_lit 138249811196902329540089646001032342910208103004133072468860295977858508020942587077966418967454529553029735399045658754058786627832931784543855637735031295338436273328436651419678060907041565912316942817434992465409466621387426541568182622423378867788479377127842844911811062724906756834457615386458013375891743090933707604955699689456136728889428733340393622557108597198775951797140375624086488251767158931519928315903747046270199451183130775500553457409606454238148524989805320172403325130115768902845563415653482334482247798190444648101679539600854878111772791928879073688085720959358959299817879429815500144195665268001848320779742016965762858702508466727862492388948488504429736123909605150641581485698172149010838342108237820163182777914431289852952342419777808732379514954211540715216668825928846893409158044287674060335373773741817643906888800940282281596035808147567128595479092377600763841943943698636514204872201703089573037342406530314406443699171378287950288609311860099530618589645295876398489553577937220907919324124723921226747943148783923183289249985404691301907385700888073837307852577161633019907238780003675464457989888578739515463179902375678626084789186897507604380220424898774609816136781153940305661997274569483675366600882219161759335644842826534196303629507535922267782048303877322243702801903582889651128987581247867519813787402659303595424166984152280106846521718040358487396978183360375763126363248161708628875431438823366049556149969089029541986373810980461979682736651882634157927210695442359103376384354189608818332581449579752022915954465592866683115472047639654510168416773091308233996978575531535762216474226296429212401675071837574638272586080635098886795391194117744736858123280527416583547520736406655828326889582160066962334697814367391086075216364391623727337679653226047276313402820482915837264065888231456652541753468049577799757938804150248382399279286653665009853747159993526697273790929757502585936187864672865747494224159184003132589834116368132576893551796920051275357571775690531726364869372769846826803388024151353016551175093838476240040199062057035454110427116968679768995367251547783592829546458576944753517855260561626105898825355830818541679669046600989948700962484068567412102735593450146962000032605825795135449030958500256572625714353889640412238775194668648696726273261224964165393742007604670587564524150689867885871923479757772882509219874360515763726848545901254813217322111558079484625139657412107872638835218429778378485567240544976896) (instOfNatNat (nat_lit 138249811196902329540089646001032342910208103004133072468860295977858508020942587077966418967454529553029735399045658754058786627832931784543855637735031295338436273328436651419678060907041565912316942817434992465409466621387426541568182622423378867788479377127842844911811062724906756834457615386458013375891743090933707604955699689456136728889428733340393622557108597198775951797140375624086488251767158931519928315903747046270199451183130775500553457409606454238148524989805320172403325130115768902845563415653482334482247798190444648101679539600854878111772791928879073688085720959358959299817879429815500144195665268001848320779742016965762858702508466727862492388948488504429736123909605150641581485698172149010838342108237820163182777914431289852952342419777808732379514954211540715216668825928846893409158044287674060335373773741817643906888800940282281596035808147567128595479092377600763841943943698636514204872201703089573037342406530314406443699171378287950288609311860099530618589645295876398489553577937220907919324124723921226747943148783923183289249985404691301907385700888073837307852577161633019907238780003675464457989888578739515463179902375678626084789186897507604380220424898774609816136781153940305661997274569483675366600882219161759335644842826534196303629507535922267782048303877322243702801903582889651128987581247867519813787402659303595424166984152280106846521718040358487396978183360375763126363248161708628875431438823366049556149969089029541986373810980461979682736651882634157927210695442359103376384354189608818332581449579752022915954465592866683115472047639654510168416773091308233996978575531535762216474226296429212401675071837574638272586080635098886795391194117744736858123280527416583547520736406655828326889582160066962334697814367391086075216364391623727337679653226047276313402820482915837264065888231456652541753468049577799757938804150248382399279286653665009853747159993526697273790929757502585936187864672865747494224159184003132589834116368132576893551796920051275357571775690531726364869372769846826803388024151353016551175093838476240040199062057035454110427116968679768995367251547783592829546458576944753517855260561626105898825355830818541679669046600989948700962484068567412102735593450146962000032605825795135449030958500256572625714353889640412238775194668648696726273261224964165393742007604670587564524150689867885871923479757772882509219874360515763726848545901254813217322111558079484625139657412107872638835218429778378485567240544976896)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece147_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece147_q852_oai
