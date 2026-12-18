-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece625_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:46:57.064631+00:00
-- url     : https://prove2.me/submissions/ce594be7-df1d-48b6-a8c2-6ce7ac7f5062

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
private theorem piece625_q852_oai : Chunk 33955650560 33971856012 :=
  certify 0x138e39f2a1957df5b6081775d076e2938530ec08000a8000021ef09b46c987b9befd9600f5d24a5eeb0eee53647039d70241d55d1d1c2f8a0094e389c6d78d2269c300f313309c0844ed4438a062b22af160cb9144ff140071f7473ef68754fe0817b6b5180cfa32b2ce1f2c0e959f34d54bcf78fd98e00ed161d4e4a2548bb032e0747b6380eff55e181d479fe2065337b503c7be300b86b39efb48a0000dd608962e867a5cb8bd3007c07ff0cfe3f61b4001640000199ba601cad684d3831cb01e3150091b89eaa0d6aa581bd6ccf54537ddcd2fc0c3ad8c365a20661785a66809a4390725b4bacc0fb0e610f98321dca498e03905d8b37178496fec3007a9444abe6277e8d8202f6e1099d7eeff43dc30220d2161e777272adf80ea010f3d8885f16ec0b2b6c420e33153ff6080c2ede271e6422abdc101e66fcd068f265c85f808e25dd67c0ae547efc03c07e5cc0b7471d77e0103da03df34cec80371406b6025e27a1d29d9762808e19a697b8020377c10067af50e612be752fab42daa01e2a5fb79eabaefc0d1184aceadd2aedc3e5819942186f8dc5858f90c02fc133feb2d74370d8970a6029f2215986bfdad3e2282900449e263896d6481bf37eb78432f3c6ec00976ba277f018fbb5fce6804d6e63cff8fc1b4e4871597869235a4384a658051c6d8f5ac37359b903cd036e6a0fc0f93fb4691292039b9d878290b62d4005785e5ca5660aa5a0819f3a9b0d85d9aba010c050606ddbee3484d29d4e3c506015db36c24d2ffad3b5060789ebfc2c0163b2f14181e3370e68f320bb25060794e81afbeaa3350604a87d6d207aa328002b7ffff05ef847cf0a541e14b8e07d9786d6ec706535a31402a065392a728e1c2608073003d734c003ccf2bdcd033068f43f0208ac260d92061da8e658679c2d4027d80dc3cd3f10a56c39606ca47d08c292ff584aa4b035f61920902c15ffa9d6580c1d20e5601273febd03389cdf1dae663765f81f4b0d66aec28b38bd000bb8e2205b378f089896a206a80cf87c2c80b2f00d0040d5466d86504e52781c44fb95369ff834e80cbec77de336ebeea43ea201d772417853c8b2ea000adffffe3c2a9338dd4ac5cd39658185e0dd19340995d0410373a355ec7e0ff3c8a23802e1f09ebe5ef82c6c103dc93d0f6efb0fb9c3a38145aa7f236271fd2dac5010bc470e1c4390b6278a042853d57f479325b5c300ea37031f0c3633b161816fa7b995c1118fc5f0c028c6cfc2715fa099e80c6a0e130b91e487749c902ceab4a14b6ca68e65d9205fb224a7f08be7b49c3002e9dcdc4d6111da5f8038c2345a8596040afc0d5a20e87f2fd6814c7e9886378f6563d00a153d5eb4b83eb17a03f705e6d6f31b57370401851d2b98b32a88b3dd35ea8011956783e6b40b4fc0897f77e2a4ec77281920556f287da1c3ccaaf404e5f44e0485df8134f8e00f4f0bf89d850d29bf0324d862dfd701457838a0406f6a0eeb3e4301f0403ff6e267765515ffbb7991ae059fb26bfe9ef3db6f4ab35e3d8ddb1113543ee780469255fa2a4d2000adffffee09c75791cf1a964019207bedca3175553b7aa2b240ce49fbd8281ca95a9564806e505ea7d8f0b2611c50347abe64309d4438882010d2e820b0a9d6da01c703ddb9693ce40e12e5d69201d5cfd68fd2b9936bc5240cee3566080d200bde8121aec71b1a99693901ccaeffb77e3d8072017ee02bdae5e74a491ae9440195d872a372a611c7c339f20b782a33bc3ac50045cc220806d2edd7a0400153ffff475e47e9ae9d977d027240674e37618603fd2ba809606248b3eb10145e687b140e0fc3e6a4de0786d586030187e58985ad1a26b1403e27aa62744e79d402896074c5744e33f9b64407140c45cfc7c12662ae21a8e027cb1da3d1b0f45fbf0121e1221bc568df4582010ff962dff5dde32f4056e2a27c2629d5640699606a71fd03a9434c15304086c6a818d43bda8f5e2807782083678ce9374fc01830d73982af6da80e6885a12b241379bd039788e28635572db81849fa9f9850d1d87f0c02ecca9abcf70a7f9e6239ea8059e8a847788d2b4fb2d90365184c5285f0eee781e8c0594013a2025b70c0f75a8d42f715febe178e011c7a5c7af57d12e408002a80005800037fffb80002800008000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 33955650560) (instOfNatNat (nat_lit 33955650560))) (@OfNat.ofNat Nat (nat_lit 33971856012) (instOfNatNat (nat_lit 33971856012))) (@OfNat.ofNat Nat (nat_lit 410938620505237243082597787440238028524103956301418205020974138974994685650665157566538450047932331299710757813991214806175186430622923069510842487500871730080644899598278265724756430194411738161724390915703222050976849247290536600250461376107062754846413857475704255041736222896389569069956206131568867352143767915203655335142093750541913904434490223004428924213646584486928932694007333279420223620611800704055486898633630978096864404246077327880744428163836946267784408953652857148249721329499885433252329911016933227875690863253597569543027847665839420293405609954784214325274053521353648162988371133724456554237967758058442726035258481823497778706143110454339312907006623066141166169908547752451333697283723403757938447859105780617424718877270765540011205049639803179131078928385180546000216194400568938430142090036146721056729886480040285062658017325394287644960526590330729370929796983451161450648102266580892952684104962112934218924766370789572687670125685813661968739739710276552397936414361607124832811851365185611806418068445768957870825812735084921832424137238127580452426531058806016082854303186643813498164110238040664230487152435858575527558701189075238099090830819330065008975381826816597950409557886721296322387983113606892006629097372947847074599048594573238719794864728256494136863221787830617956097892781094507605119886441191652675946628549858410411650521941336518256204744351383310166017803551801229444462755899897245181792676431514819010345329477260292688011467829097483004887802354718768317495573047605052423474714287311236661393182974506138142325643870065111358772900484038150006686995965409648575428752940401242757421352594845061248276976084157365656191524265821363977172061208995601114593152679054300214020400173448295054802658129081234715223270266657367418595352769272585564377442256532786343989419437955745065768577207994495300760459683686073795954455093979962693621692222709233343305230580285728322785897438834133418528161982331823913798740875582440321551269046421226941858015530207617838896424062947319032763110489553980372856943830266518491525317049366383683638981503777380369342094758423405118674651346306487769540598085930839655182077053825900022691071059143222332464282111400161493250917427393272632668692922396022536049765724775047007023484221810406004315368535676652380628672224452378964855977121307173546839812401123211881708550518980808880911044584385346406330789688353214264173888850333101468089380456328698863114569882854682681862784354878065170816462506142081273135530681947136993460082747261189281697105392603658547840062941217126652394962208498594100419468185320919512091346249004740260649839423386795019997252759363838709438801975358231425867057545933422983169837091633526061662688234836286606754568463619225110736004005210396783763730758664214160086737224183825682246014789947870408373762408845444557120946225323940091201261633295812459514166612131773878391180021629925803882778894859907844606702956239501927615104495834602339105585269086049176296283380459258685001299474089376918470840910546056391638823196117176496978346632231574221522338712558241055365932255987699503288244544523832419363670068759360207703773871086604831361990197578792962866517347149522920930288626963346183551907088508421526619888430876344358453138680606423223519525247826831872912821075536741330661915425079914691427345075708939216813459055092973583220119656259033719881893466347281884723016788749810164928749621871467064587164087107388723770046240108241584912280105053738765671429813166563591235428717133575066321944565660868772617318879698932790040691454786590117375714408677856319263963611224253922094251090710425665759431336571049646896293923235004017847706803684834717232613484546994579864728109064) (instOfNatNat (nat_lit 410938620505237243082597787440238028524103956301418205020974138974994685650665157566538450047932331299710757813991214806175186430622923069510842487500871730080644899598278265724756430194411738161724390915703222050976849247290536600250461376107062754846413857475704255041736222896389569069956206131568867352143767915203655335142093750541913904434490223004428924213646584486928932694007333279420223620611800704055486898633630978096864404246077327880744428163836946267784408953652857148249721329499885433252329911016933227875690863253597569543027847665839420293405609954784214325274053521353648162988371133724456554237967758058442726035258481823497778706143110454339312907006623066141166169908547752451333697283723403757938447859105780617424718877270765540011205049639803179131078928385180546000216194400568938430142090036146721056729886480040285062658017325394287644960526590330729370929796983451161450648102266580892952684104962112934218924766370789572687670125685813661968739739710276552397936414361607124832811851365185611806418068445768957870825812735084921832424137238127580452426531058806016082854303186643813498164110238040664230487152435858575527558701189075238099090830819330065008975381826816597950409557886721296322387983113606892006629097372947847074599048594573238719794864728256494136863221787830617956097892781094507605119886441191652675946628549858410411650521941336518256204744351383310166017803551801229444462755899897245181792676431514819010345329477260292688011467829097483004887802354718768317495573047605052423474714287311236661393182974506138142325643870065111358772900484038150006686995965409648575428752940401242757421352594845061248276976084157365656191524265821363977172061208995601114593152679054300214020400173448295054802658129081234715223270266657367418595352769272585564377442256532786343989419437955745065768577207994495300760459683686073795954455093979962693621692222709233343305230580285728322785897438834133418528161982331823913798740875582440321551269046421226941858015530207617838896424062947319032763110489553980372856943830266518491525317049366383683638981503777380369342094758423405118674651346306487769540598085930839655182077053825900022691071059143222332464282111400161493250917427393272632668692922396022536049765724775047007023484221810406004315368535676652380628672224452378964855977121307173546839812401123211881708550518980808880911044584385346406330789688353214264173888850333101468089380456328698863114569882854682681862784354878065170816462506142081273135530681947136993460082747261189281697105392603658547840062941217126652394962208498594100419468185320919512091346249004740260649839423386795019997252759363838709438801975358231425867057545933422983169837091633526061662688234836286606754568463619225110736004005210396783763730758664214160086737224183825682246014789947870408373762408845444557120946225323940091201261633295812459514166612131773878391180021629925803882778894859907844606702956239501927615104495834602339105585269086049176296283380459258685001299474089376918470840910546056391638823196117176496978346632231574221522338712558241055365932255987699503288244544523832419363670068759360207703773871086604831361990197578792962866517347149522920930288626963346183551907088508421526619888430876344358453138680606423223519525247826831872912821075536741330661915425079914691427345075708939216813459055092973583220119656259033719881893466347281884723016788749810164928749621871467064587164087107388723770046240108241584912280105053738765671429813166563591235428717133575066321944565660868772617318879698932790040691454786590117375714408677856319263963611224253922094251090710425665759431336571049646896293923235004017847706803684834717232613484546994579864728109064)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece625_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece625_q852_oai
