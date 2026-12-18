-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece251_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:33:38.634494+00:00
-- url     : https://prove2.me/submissions/61c489bb-c7f8-473a-8044-33a0baf69b94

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
private theorem piece251_q852_oai : Chunk 7571557672 7572158108 :=
  certify 0x1506069bd3bc7799f0ad3f9ebf1d32d7fbe8cf909268118f2bca5a05afdae410026aede9f2d5cae517a5572b81dfb505a24459b8dbdd74cbec7589468a868601b8d540d9f9d693700e018967243d054c2e73a7ab8003b3ef646a8b2cdbc6a51f5887bc917b7e1aa68017475142d1d97c7c2549d55022ea4eb12386ffd71e5c5ec0a94187a0c8a4ecb002841c8e3e2d7f228d2aceeb807b814aa6a22c3edbd4a0ddfed5b7459903dda680094e85ca19602c7a024351036d3c3286390261dc0d0ba7f71a13d7ae28934037d1047b8d699c327e85152c8127cd2ab558ab28dbcc03db40686a66bbe76281143352af40bb00b900eee8e426d12e736cd1a7a981567a3372848970dbb7e468cbfcf292248cb6e6800a027efe90aa0db8fc0306886fa331861029eefe881b34250c59fc7db4f0f3b4610195d21c0221804603b8747cd719661424d014d3915f7233c197a435751a98a5c44cf410012c6b3ede67d779b2462a2018abf03bfd4fe4d3abd53f24756a4532d56b9601ae8dad59ce91910441fded7034b8c14e8300d469d28602c30d31a5fd97504b00f5c5d7539946b2d2104cc6b8193f1c1e0035a534e9a700bac13a9b6a2775a580c98131a58879100d410009274d5872e19c26efe58133c91afa8b7b334eb09f5956bbf06d08748920541ad1e6d56e57043f0045ae234119208e2f5afe298085552460fbb2434ea6864c7f2f86e953beb9201ab3a873050267d67be92d300b7c9eaddc0a1f69ce76b1175421f90044d44b00debf2eae840d5b8b0e2de981bad832d288dc2b4e4463193797616a5d73c9201de06584193428608ea9c096407f4cf0ebc37918793baf944b1c7659185fd2c0251252d8fac1aee4a164ea606613b8f003356cd3a152e0121af3895026fe481beacad37fbaf6c23d00a0cf8537ca81a02ea25f8aa068756453ab111cd3a8001e7ffff616be673f3886788079a68119f65ca93b167219e37cd017f8d252d6cc9f3455919a03cf588147f33a1088db24070def3f94a505c25fb5960415fb6f5af6ef026def240f349bb0fdb68f2f22d8e052f3a06d6287e581aab240f783b5f09dc854e04e8e0359dc4b70ac2a9f56b724070a459fd12dbf2bfc5b96024fcdac0d7a4432b4dc701d1a51dbc7b261f9c529202eb13c3f93203c2d1f32406700acf4e6aacdfd55e48166495071529f6296fc00c0d948db0cd434a808e00e45f8d0a979affa4ac7018c46fe87717b0fb5f39204274235695786d410cc701ea53a8ca90fa76fdc59203f195e51542cfafaa0c7027323fc4be0c4df46fa381a280fcec5afd4d1b30c0b9f76d08b788b7e636280adb486fbed37fd04c101fe3bd04d45f4c96cf8a03735b301f9fdb52d70405ecd2e6197ee37b2d62808b5fef3f4890f16430c0fae05275f3d641ce6081525100b54eff65c630c0cc7d45e81bd2667d7e0110eba9aa2b4bbdaf40642f95a666966ca398605ca75e28da3dc3d43f02184473799b55ef4dcca5805fca16a13933431bd034265471a33f9f115f80927c6c45524e898030ccd0200652aaee06e3127a01fd9cc290a0115b510acb01e9f6395ea4bf6c87a064ac26911dcd72bcf4016cab0b2b93ff8f1e8126a8fd76a4619114f7f2c07c664af81f463500d0b960614f25a15789c97a129240958ad99eba5058d76006ccd0bd0123ae5bb03594e83486d8a739a26380d7d4c1449fb6ad2ec0d4d3a3dac67e36e14b8e07c438a895d42623702290723fca42c505d81ac10e6a06bba7edc082ab85d1f9bca59a3e28086c34843ec1cfaabcc50062f1b9ca435f3ab561802bd500ccbe79a1e8834fced9011271a2615c4c369f491084c5facf7fb700bc2a2e2f702388e582001f0f0d377da66ab57bbe95403571bd5e09bc016df29f77f68977d54becc300b187a0109f0d67bfc3e6ddb2033d5026e0e70c54e3d800bf800228000a80007800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7571557672) (instOfNatNat (nat_lit 7571557672))) (@OfNat.ofNat Nat (nat_lit 7572158108) (instOfNatNat (nat_lit 7572158108))) (@OfNat.ofNat Nat (nat_lit 1848830994223135312263549411415926989578751122151281829608220110171937266511901527827260345864562503006827807447082859884794317188345878491134675774493923554928653779556469303237774129147190183878197075788685827975037840642110184256689583204862540262243177090532525666986324653501665398826778816186884376700000663811261849839083805384200977232235571532638439720319480987873336890967715280069808361249102699145461512930005037353235751292900090983424365829223172851844710774230977001575730473561454985562109857199228102064619152898803184089955085911383447028559621900497408335203464998174114994624486341644624174021854791037743249988522322989906149063412212676428778135655232621288501625689229657618089630684188627821473623397399752917939427006784574871478978238685220580280852167605997339340435415874085279224857536744488570377772619654707354203744879717296653912334057206831945470277197552155828572594969133917271422048599057673796187511967829156548238090548208405718370378730386300733263357223850976392365649949889985538577306239862175805024514517123232885121814227849778577178087208398316903395385942996620710612201018524506317975752609800660622593214648217686806610252125654335493388640502509772555523298265567106255573059621090930500342401673518470725243142116295416326963620539596587904039599470611283210424050547051259265775460417484145283861473046704962933628687595669784289760962558335461834284780411903049454919624772300932283254928501489910573509894060953307003546696199066223116867711909443787026128904857895654726625809432801362932986709913873754533626165824563965195551995755024498811734090655937219737764859426822331145136923551430962301273416309664573224646238737959867179042146021379594001525441856496736545857916501278810303845845598947051520672390193563561731737906418282571713633133717218779337202326267999198655519059077926605491481902911941908670914073107797672250397781525414925276206445209377830354076529905599055260196366775935649529831777584015578811528382274211009674376343486332128615556006589069962726675081843847537895180984978063889929085765745727851842473889471264658816668088925941965620543819726766685221322672557939911382159030381385037427357547257370500884639613555263744988683603340166280216202877870673152642956390349943772468165046905474260486131321134375655435544371759932909216203438854796373010696578344261619946398388075229186965728268508761796763490103823809858438757642049204911746152383160485487117015817021464020172020855827743435654576185551719054108976300242068397453238220399695596239221469640065395864717349540692210527265208785146529828424144665508886396086548036274305052824861524952262803397231235140756073342644087779038440883449031053941417859961138708795045933520812673950898260906037173668949475581428729950872726060921088292653018506280694074938325620676749305516623802265261418347863097408146853525605716002249920877257908422197669297887783252999806573334871781518630175940989130837525650661973720475141836672390588286862510572435842510509780691041603329134504231456887266195565428929006001501839795557678647993197081268430851443398433502689494280831721419520907698536270206905713672910337446100557109648025077225584050855650302442746311052634828292005755069223606037284443827043773296209995805963366971510008804660775222522750352713046183627619959148115474353984087478283641810856920448253889066998987616909251837953) (instOfNatNat (nat_lit 1848830994223135312263549411415926989578751122151281829608220110171937266511901527827260345864562503006827807447082859884794317188345878491134675774493923554928653779556469303237774129147190183878197075788685827975037840642110184256689583204862540262243177090532525666986324653501665398826778816186884376700000663811261849839083805384200977232235571532638439720319480987873336890967715280069808361249102699145461512930005037353235751292900090983424365829223172851844710774230977001575730473561454985562109857199228102064619152898803184089955085911383447028559621900497408335203464998174114994624486341644624174021854791037743249988522322989906149063412212676428778135655232621288501625689229657618089630684188627821473623397399752917939427006784574871478978238685220580280852167605997339340435415874085279224857536744488570377772619654707354203744879717296653912334057206831945470277197552155828572594969133917271422048599057673796187511967829156548238090548208405718370378730386300733263357223850976392365649949889985538577306239862175805024514517123232885121814227849778577178087208398316903395385942996620710612201018524506317975752609800660622593214648217686806610252125654335493388640502509772555523298265567106255573059621090930500342401673518470725243142116295416326963620539596587904039599470611283210424050547051259265775460417484145283861473046704962933628687595669784289760962558335461834284780411903049454919624772300932283254928501489910573509894060953307003546696199066223116867711909443787026128904857895654726625809432801362932986709913873754533626165824563965195551995755024498811734090655937219737764859426822331145136923551430962301273416309664573224646238737959867179042146021379594001525441856496736545857916501278810303845845598947051520672390193563561731737906418282571713633133717218779337202326267999198655519059077926605491481902911941908670914073107797672250397781525414925276206445209377830354076529905599055260196366775935649529831777584015578811528382274211009674376343486332128615556006589069962726675081843847537895180984978063889929085765745727851842473889471264658816668088925941965620543819726766685221322672557939911382159030381385037427357547257370500884639613555263744988683603340166280216202877870673152642956390349943772468165046905474260486131321134375655435544371759932909216203438854796373010696578344261619946398388075229186965728268508761796763490103823809858438757642049204911746152383160485487117015817021464020172020855827743435654576185551719054108976300242068397453238220399695596239221469640065395864717349540692210527265208785146529828424144665508886396086548036274305052824861524952262803397231235140756073342644087779038440883449031053941417859961138708795045933520812673950898260906037173668949475581428729950872726060921088292653018506280694074938325620676749305516623802265261418347863097408146853525605716002249920877257908422197669297887783252999806573334871781518630175940989130837525650661973720475141836672390588286862510572435842510509780691041603329134504231456887266195565428929006001501839795557678647993197081268430851443398433502689494280831721419520907698536270206905713672910337446100557109648025077225584050855650302442746311052634828292005755069223606037284443827043773296209995805963366971510008804660775222522750352713046183627619959148115474353984087478283641810856920448253889066998987616909251837953)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece251_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece251_q852_oai
