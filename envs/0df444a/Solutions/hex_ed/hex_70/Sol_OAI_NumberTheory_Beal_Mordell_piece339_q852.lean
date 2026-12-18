-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece339_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:36:57.799744+00:00
-- url     : https://prove2.me/submissions/e7d7626c-e07f-4e23-ae49-7e1a67a0e48e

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
private theorem piece339_q852_oai : Chunk 11465566248 11466570244 :=
  certify 0x178db5fedfdde11aac16480629ff28a79cf383688c903f337fea7b1ef8b4298a07f7dc8ffac528e5f67140f1b3b855a387e34f7e065490d305bc1e78e45c702552f632b62c218be3e38115c2726be2ac4e68cc501d3566166707c76153e380d2f103e77ba5287cbc5026d9592bb442b393cb8a030565175f88c03a42314093821cf1caf76ef77e0636c6db1e039ccf2d04063c0bc5c956a5c5c81f20fbd275235ffa3d015b799f9a156c51dd81ddecf0c014b2cb31c10001bb4167bf33c5c2036581faef150ff415f679b0c0ad18a13a5f1615a80d4385c958c60b2afc10344ca15c4f4a54541f81d84e27c02cf008e7df1c00161b686f838a4f760561ab499d3fb953fd0724078a787ef9092f8967e00f48a703477d7c57f04042d809b837b5fda80ef5a99c4fae9f7baa31c02f007edf6cf25afe2628108cc98bbfe5eed90c100a44f496b6f7a261683871eb80db6d11cac17b2cbe2752b262021d31cdd778c6a81586870bcbf8ce0dbf483239e93e72111d068fb6a8036c79db419c266dbe819dd5512da7c5952d8e06943166cee49b1cbb00844f5b038d7c620291270ab8133cf32d6046becbd43ae04dc8e63d8f796196070bf208b46c32fe1f04033c1e8637c7be5ffffa2edae05225655cb1199cb6ef4e71ca7f92877d040f920714714f185760d24bf01298e82bcafc198fb13a86aa0681f817ccaa6eb171886ef2ad9c4d538a07872200055d1450bb00e42e97e8bfd0771f38a040d55e47299b674bb00981d4ea5f89331846092064d8c9acee7eae8fb0403c62fac12d99604d97232fae001ad70be39785036f0748a5551bb6b7e1d6d92025d393c0454cb34d4bf70f263dfe4ad762807b62143d2a83cce9c100dd2cf47019c735d813e5809922fe2c4a2ab3ba90a955d6b28b387e032ed2650ca86aad9bf0061e241e1d74592a8218010308984ed2ab16060647c5ba8e53d9a41ec3018181c6022eb58444c4b8f581813556ffa4c652b0d18180384d84e328ac5ddd5d4d64a7c01ef4479e022121fa53b714ab0491403ec961e89eb9311e20805039a6bfd9aa020ccc984d50009028d480f065db765a9f66475d9e17b33c46d1034fedc6b583e57661d77deaed88d9d1dc10212e3721fdd35658360b00e68ca94b310b3c029c56d267a0d27371628177d157b7b91796dc03ee5811243dd7e517d449a602bffe2d71f47326baf4fb9604490f75f945f5126980145c6b5219a6b0e0984d88a5ed179c591cb9a01609b426f36a300e3e977ce22c216e06d5bd2f1969283a82eee769a96ee43cc268818f27b98767640e463c5000d5e70ae37d24e45f804aa5d279c398ccfb1e8e2dd90094eea31b3a2361e0c96671aa59fad63cfbf340c15617a1161758646c61f946e53c46f2fc06691f3f2545386ae15b2065eb40eed588045045f847cedc31bd5c35bcb2c0be4fb4439c1ad40d07e4801ad317aaaab59e98fc0177422da76ca38da16d5c99b6006b4c5eaaaad67a63efcf5a69fc872b527d29211a20646ef3d395fd8c39191dcb0234d8bf381cf119ae0646ef3d395fd8c3939612619358041aaf939600619ff601eacb2f0093aa90f6b553ff24d9605ff0aca741a6b43709bbe24db32ca9f8a0205177c19e9849d00b52a07b7f7207fbdaaf99e845b7b5fe5c780cd2be8a0033b63a552e8b30c3b85ca362dbdaff2e3c06695f450003e66b329534e0e4f4145a001d1ffffcaefe85422ee907b661816bb1f78c8edcdcf13ec902b69c83936bcf08b26de580c9b2f1339f875afe2d4900d7b42f08473e9543f23819aff79874db3f9302f1c0ca5db5dabb563a61e8014ca37d3710efff19c50331b85316b7e8537b98a028ffc4341d3cbeb53c302747698e71157dfef8203f803238f4301f6e30407c2810d40c32176d5e2480276bb99a35cecb124a4903f3a64e89758606a00714657d0a2606370231080b67fb19104d759206a376c9d46a6a35ef40800808002a800017fffe80002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11465566248) (instOfNatNat (nat_lit 11465566248))) (@OfNat.ofNat Nat (nat_lit 11466570244) (instOfNatNat (nat_lit 11466570244))) (@OfNat.ofNat Nat (nat_lit 55842770524399780986759831042288095502502300751711693238088103485607386119030456738338651113401327489487941544341487837698975514388041003811875210412524447245862236160883261385915494627010671332528992515940658564694141940949384349908585415301039537583541872046391362390613112842992009393056712658032880610358124314871958699118854992302188796301710620482896680088769459263299313089686501708093226463634868791859220306582025218653373678014682851139863154206137231846803429488076567689240278951695520060003953713716313615630476099987172480819098103714170049946899446350377283144456360868564089948660646200986771915146847724453917359241979305751782836306135705498447249840267459861644576781400018187479623973769617690285176077394751574897382509005760257426525252802811990476976464790524150459292937006862291925452685380689192769527481232028916765030646036982591445733656082150211316442076398060572142281256038051993202006911609193867331888411134792987145840122296264906100790138845737022761275790755223162040154064222524403436717257272444986637801290972755635920641179669007464315440960750111468045658505847671510523447241941792604915970138901338967171641788227919464052821907740174887817910029959510259895898086771100760561177765971823049341391004690060750980282444194978653774989024349822757333060133569966787512217485324817681742102488970845978363974692891797383013760281190690991003529732587209108999573552219561542222750071149252430595863653110999745641379513076089317044673804834034514637916118451448599711575668350196265159412958430105898693756527229678785432170007496960943640399349554186316191671739912167226738337058155494191219100339093516260749344152788072483393542503401136206331984235868750728413751935368681103747398368876586823137168119236862637576755288550318025541340311833414118657281566083444321597327120819134170105803566705885021619874511499916395346608641857833112957182011673458164693989515134804961119256304309924593994644458413095402563449481447411126673659515922370408075378200357883257039482495355141661878889572287673670053336509034657310198702032190633368206582302617808231148929330138023830442089561825545636958197336845166521901784652842646205229522318606638408824297379512396605999853797191478587510635023049790678903277971137170052075468721885371969929295814356133438039707504602935776003994019215136644348776014704831999905167314236275676771067804544317083639578410176745356739962412599070444787458890915644088608825479481853077743466553190988141058049477723494830264894323533475690490406611977676513293621818363846432721442941734683471153554665597788338222967600544638919938179659251416804778886506902338053332842243575688325453132930460707833439242091382058717685155988618942077173372807514034786694031589935199410017755290202844296193558227751851248965981068398767138974688031243303069021934282264882507973894041702138051163917837098851830849029621000704045387204508150459322145370882971177313913651796049873656511770515248826163118214073886137083412102606550719802209627874396411173187569748893445479580089796460662442127988724956313438880641609882761212063080721283921183039292667808409016341166133257966849330198207265923312003706228595140926973389437395663469336044460621258807346041347057955416752149267853035882063372312249070145117507454682649614698517482521374025815971363472325604211792751202491398099426948606189405824076257306666975206730767731274556936468678984834940065917321683892997181904781314) (instOfNatNat (nat_lit 55842770524399780986759831042288095502502300751711693238088103485607386119030456738338651113401327489487941544341487837698975514388041003811875210412524447245862236160883261385915494627010671332528992515940658564694141940949384349908585415301039537583541872046391362390613112842992009393056712658032880610358124314871958699118854992302188796301710620482896680088769459263299313089686501708093226463634868791859220306582025218653373678014682851139863154206137231846803429488076567689240278951695520060003953713716313615630476099987172480819098103714170049946899446350377283144456360868564089948660646200986771915146847724453917359241979305751782836306135705498447249840267459861644576781400018187479623973769617690285176077394751574897382509005760257426525252802811990476976464790524150459292937006862291925452685380689192769527481232028916765030646036982591445733656082150211316442076398060572142281256038051993202006911609193867331888411134792987145840122296264906100790138845737022761275790755223162040154064222524403436717257272444986637801290972755635920641179669007464315440960750111468045658505847671510523447241941792604915970138901338967171641788227919464052821907740174887817910029959510259895898086771100760561177765971823049341391004690060750980282444194978653774989024349822757333060133569966787512217485324817681742102488970845978363974692891797383013760281190690991003529732587209108999573552219561542222750071149252430595863653110999745641379513076089317044673804834034514637916118451448599711575668350196265159412958430105898693756527229678785432170007496960943640399349554186316191671739912167226738337058155494191219100339093516260749344152788072483393542503401136206331984235868750728413751935368681103747398368876586823137168119236862637576755288550318025541340311833414118657281566083444321597327120819134170105803566705885021619874511499916395346608641857833112957182011673458164693989515134804961119256304309924593994644458413095402563449481447411126673659515922370408075378200357883257039482495355141661878889572287673670053336509034657310198702032190633368206582302617808231148929330138023830442089561825545636958197336845166521901784652842646205229522318606638408824297379512396605999853797191478587510635023049790678903277971137170052075468721885371969929295814356133438039707504602935776003994019215136644348776014704831999905167314236275676771067804544317083639578410176745356739962412599070444787458890915644088608825479481853077743466553190988141058049477723494830264894323533475690490406611977676513293621818363846432721442941734683471153554665597788338222967600544638919938179659251416804778886506902338053332842243575688325453132930460707833439242091382058717685155988618942077173372807514034786694031589935199410017755290202844296193558227751851248965981068398767138974688031243303069021934282264882507973894041702138051163917837098851830849029621000704045387204508150459322145370882971177313913651796049873656511770515248826163118214073886137083412102606550719802209627874396411173187569748893445479580089796460662442127988724956313438880641609882761212063080721283921183039292667808409016341166133257966849330198207265923312003706228595140926973389437395663469336044460621258807346041347057955416752149267853035882063372312249070145117507454682649614698517482521374025815971363472325604211792751202491398099426948606189405824076257306666975206730767731274556936468678984834940065917321683892997181904781314)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece339_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece339_q852_oai
