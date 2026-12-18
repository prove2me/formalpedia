-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece165_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:02.91402+00:00
-- url     : https://prove2.me/submissions/4b53cff6-a92e-44d3-b653-a12c6bdc9495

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
private theorem piece165_q852_oai : Chunk 3816448816 3816468272 :=
  certify 0x5a969c40d7e65c367a0352d3881afccb86cf40ea85b906eb043f54198e06b62ecc777d2a6ee4028dded3d12e53c63228e047b567e39339148cf40846361adac29e4d719a4805b449a7f541cbc05ef330f0f985cc118a281176562f74af8ccc07bef1f0e573cd49c81d978f3b7ce37db50382011739d5cfb6c2a180a0cd25078fa25253a674d0290896abec8e8e271f0c20d1b0c6e2ec31d0405c70c08d3f1552a4715546a80f7a7e1bcd36ccdb8f5c3522163264621dafe5a781d6300ad1a78de56341014afa1bb599509981ae71314f7a26230bd035ce2629ef44c4617a029034e33c60e9eaa9c3054570273ce0ffdbb96969e438f3597c60f1bb822524030dc7a8527053727602c6b68bbfe360f4a2ca895302577efda52b95763b60b2bea1cce9aef51c096896bf2bea5eab760307bd05daae888d8b84497540aec1f271ff61bda7184708a2130ce36fb5d1c04f2eee2ea2db4d9c8090b90942ffba66e6e614d0057dda430e651be43e987faea4a2fb5f364f01ec5582e46516a9e1663814e07a0dcef17d6aec05c05ba942b6581a0a2771a6048b244b15a8dc32daf75ebd50c2f33e64a8a005c3055781027573b0162c3aa0af073decc603f1eb207eb2386a9ad94136f9531862e636bb36ddae0a7804d328e6892f2cd09220235700b7dc0da1805cba684594dd79b6fc0584c83c207736606947cfea805c9c179307f276dbb4db72ed91fc48ec11dcf9e06368259f2076b33a8622bacabcc4ca912329e039fc07bc9f0dd6938d1403ab23dae87b7839c80abf23a10a16789b6e39f755007d79f2f94a9570b4f35f238d359a414103c5479c68399561a06de59cd32d44faf9f2c0e0e37f9ed1e45698a080ab29b917fc198e06d8632d5902a37368db0abe079d7cb11bac310511c53bc805075c03b5e7f0691e15dca36d93603f37c9fb3e32406257b247dad557141fa3e69f0af72f5df4b0110e0bcfce599f8dd28a06371e18ab1476f53b011e2cac8bbf831174cedea205cf09d5a321c14d3b49b44d8047ba20915eae9e018536f8f386f2ec9259af541dd953a7a68a05c973e5a922b60c7b0f93a30d2f747b16a203cfd122a476984c6e0c703bf2977cf3b1c1fd5f808637416412c4a9e35cc4d100f258913cde9d8771e218dd05904b12a78d731344069dfade7e3d9d86e769c06442dddd9a3f7c902aecec7ab649722744ed5fbed907ed7140abb3b1ead924fa59974367d515c81d51c02646e2e8a43958a69a280b19337cc728a1fcec0706079cc9c3961d5732f1c1810e8b193f0728d5c1810e8b193f0728bdc1802f128bbcc8a970605043f4011e8f16184db9ba956e97963818b0c26dcdd4ab74bcb1c0373a8f00423aa0406081abae8dc422e89523d012008a12ebc798672cf1e7b2d80e3f1df4320aabd37e9f997a95e21aef25ce86c80e3f1df4320aabd239053e839fb99f785c39e038fc77d0c82aacd0368e6701abe17f85fe5817dc929a20da8b142769bf880f97ff1e1813abf53147a73ea881ee52bec769bb09a3db601a92e1b977b17b2f6757ea628f4272d90f5839980336a1f58f5c03525c372ef62f65f5b78e251d8008c8000b800007fffe800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3816448816) (instOfNatNat (nat_lit 3816448816))) (@OfNat.ofNat Nat (nat_lit 3816468272) (instOfNatNat (nat_lit 3816468272))) (@OfNat.ofNat Nat (nat_lit 4547285461499245034392546475642894596268726485926368636682178281510234355392017947208737899139192358899873110351939220181426060096580209007073707195992596369585255462173709300569536939340291356478052391283113146808476901096994753164994291570816593666853009003044986521731109500133542155311567350444603871447135693891291824119437437468382971972918874483984852891776107443826094713446914954976413537997548288350119684068863847125278656335858467016795657389505188301228163253961040568506454371484019369738807771019270085171485087571981193055639498716437905034808369148915021209259563907420357447786653330959399374337950152688951534058409364755108535110768831684884497328475331173567590887614955299340836893787073626114017047060162848323635270163188968506177817686023781654510673743183060992839891021692675418622747813486881756348243210107627973914052688603099117405518986550932119373509284566647574452708792841388390264655431916983931959219859964169141134849374253115699283469299039995578190623127968033783500582212467097133206341581458543400262944491275607677119179934539111858254166219847659342279155113102193740489915088894922512078285650666889979856310306049800862490930791577387729681566975587616646136886641031876426115043991745184486998268821451397473436529643668900145245816013946121518224241134754477991072418834585287993419851002218413051127059765271770639024851045033840915698642509808340889705165525075444650350722033962269913790356614037795624536484336217649901437546360427315553609858208569091326298508835439305474706645834916812628117896994526492138340912638434559264442412500636641284039366524390727925821126699977761037133886844635629953019656158909019647775792429557976539335885422871653517131074157110813271385743510280211187236371464360327178869459152683014404331805354966079936851227856453870990394317778688965130337705874180413133549490979945042164179392898230360074784723310359961571798688252621910391779500913916545443955967936739008039096859043764113292816488168916296894574577960988244341670902470581209485522478773622427234653198261246669120304111934421144271537774933709765386859798628471866080767573973614411811743282561344621695524343664901918633182607726892386757066146146607855520955084456839440769728590913100999891603591196813320180319413775526157391215428172066596313883532174340287663078392273877530949011835199732058505854016990497375115192892397540594501188285469167516135321421396857865790209035500344891801859101392112027918595050017910569285337663215744542139503021830906139411075364551254378027244940770682607119823621196333383772834425849241798506825979039263081426692248990224569957155369957848752272901363783154532542429667376642137143485947911916983976133603618839422884994254103990279251841118857053230641061966564991079467844953964544) (instOfNatNat (nat_lit 4547285461499245034392546475642894596268726485926368636682178281510234355392017947208737899139192358899873110351939220181426060096580209007073707195992596369585255462173709300569536939340291356478052391283113146808476901096994753164994291570816593666853009003044986521731109500133542155311567350444603871447135693891291824119437437468382971972918874483984852891776107443826094713446914954976413537997548288350119684068863847125278656335858467016795657389505188301228163253961040568506454371484019369738807771019270085171485087571981193055639498716437905034808369148915021209259563907420357447786653330959399374337950152688951534058409364755108535110768831684884497328475331173567590887614955299340836893787073626114017047060162848323635270163188968506177817686023781654510673743183060992839891021692675418622747813486881756348243210107627973914052688603099117405518986550932119373509284566647574452708792841388390264655431916983931959219859964169141134849374253115699283469299039995578190623127968033783500582212467097133206341581458543400262944491275607677119179934539111858254166219847659342279155113102193740489915088894922512078285650666889979856310306049800862490930791577387729681566975587616646136886641031876426115043991745184486998268821451397473436529643668900145245816013946121518224241134754477991072418834585287993419851002218413051127059765271770639024851045033840915698642509808340889705165525075444650350722033962269913790356614037795624536484336217649901437546360427315553609858208569091326298508835439305474706645834916812628117896994526492138340912638434559264442412500636641284039366524390727925821126699977761037133886844635629953019656158909019647775792429557976539335885422871653517131074157110813271385743510280211187236371464360327178869459152683014404331805354966079936851227856453870990394317778688965130337705874180413133549490979945042164179392898230360074784723310359961571798688252621910391779500913916545443955967936739008039096859043764113292816488168916296894574577960988244341670902470581209485522478773622427234653198261246669120304111934421144271537774933709765386859798628471866080767573973614411811743282561344621695524343664901918633182607726892386757066146146607855520955084456839440769728590913100999891603591196813320180319413775526157391215428172066596313883532174340287663078392273877530949011835199732058505854016990497375115192892397540594501188285469167516135321421396857865790209035500344891801859101392112027918595050017910569285337663215744542139503021830906139411075364551254378027244940770682607119823621196333383772834425849241798506825979039263081426692248990224569957155369957848752272901363783154532542429667376642137143485947911916983976133603618839422884994254103990279251841118857053230641061966564991079467844953964544)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece165_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece165_q852_oai
