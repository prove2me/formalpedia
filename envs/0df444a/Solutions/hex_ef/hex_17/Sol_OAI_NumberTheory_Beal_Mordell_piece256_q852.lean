-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece256_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:33:48.812009+00:00
-- url     : https://prove2.me/submissions/d0c2633a-c86e-463b-9ca1-6af8c5668377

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
private theorem piece256_q852_oai : Chunk 7575172744 7575840192 :=
  certify 0xc27dbc90be0a3f7abd9240acdcb88bba1a56045a2804dc1b2f74b44dbd32f1c0df52a8f6cc43d67d7e0229ab79b3e1cbbb5174700a2f4a23fe64757988201ee62306bacf148e1a47002dc286b3810c0c4421819b9e394da7ddf3892f1c0d2abec93b15248a1998e03f60824a7e6a202791470016de989100ae521221818fc06429a2d6b701cc50005ae167de04b74fd78a06487bc1a208da0fab430007270d99af08c1dca8a06985e452dead5cfea51408b13cc52e0447d1848601a6439e31837c5977d14077368d837131578abe2819822fd8c894f718b10c094e36a9dd804dd5ba08079c9395598e0926970c0828e5798fe72d1b86a280503afa9bd404dd29f0c01a023a4de5527639086004e44eef69179a33b01eb878c6fee786d2428a02d90f62a2fc4696e40762c4489744be5ff8e28128c81c44d7356f1190c00e8d366bdb81aae638602d1b0acae8e2d5443f02527126672f9aff7e8201200859a81fd2e858c3016ef86a9f129b809282015cda50dae352229b430149fc1da7321b669882053e222f3b09a4a2ecc3001dd2fbcb303d216c8207033ece6e244382670407591dabc6b748aaf0860340334ac3369ddd454303d5d0fd16464e02ec820280c0dd41097e0701c300f90b6182d60f7fb68201590e07698f24c40741fe53ccdbe562b7e06502096eb21a0eb73f020718fd9bf8458240820138194b1437627c09040ac19832dd51b34247e0203457eb6bf725989040f86e0881a4b7966e7e03c8e24482169f7857040e6ba72c5a488f4a7604ab139764bb2fa77d1bb340c5a919ef8e37d263a08124823145affea4a64294d01fc1827f7547f6808820301d2bd3d60aebc3b00b52e91659546da69f800ce868ba9f008cacfc0705272085e8193e6e08111a79034d713f0883fc4d03ffab0a6e05a02da1f807430cfa52d76bfd3d00e76ac7fea102e31d80eee7337b135c6b501c44148786f07915c3de9a00a605fc4e803591c3f02001fdfffff5dd9e8258700a51de180f6b579b18cdfa0a925b2c02c17efa0ec39f761bb8e017f578cfda830d116374b0242cdd8018cd7393f33e581bd293f0df8795aa9af1c0e135da50610f620f80648197347d64e6d981352b1c053318a66e5d8aba57e042c09d905ea44bf58672407ae55f95e601917a9ff9603ca0d788bfd5963a47924092ae2724fd58a630c18e061a6376a23470731e4c7002d6fb36ad97b94005e381b4f2edeeecb672740f1c0761a3376e898e76b778e01e552d55292262d6ab4703d9daf74cc73a89fd08a047d8c7d53d900b5745c703120472f85af74713b8a07dafb2db9a8cc77bec302778f235dc695397448a03c49c96abfe4d2cbd5140c2e51d196ce5effa5a280f3b2c4a5624ca9d9c4502cce5a0b44c0fd12378a0158d415a64045fda043024194d731dce12a66e1817ab36324c1f59e1a30c028ab1b463fb580d6e0805629a5a482450801c1013690daf7299defe9f819ee23315d54632aac103e2f4df7274264197a0722cacf3fb8a30de3f0302f61992b869c820820090ea22f07b648fd9a84b00c55425c4b85ec459f80a38b1b7acf66e18bd02a3423072def146796992065f75bc6181701adbf01863a4a97c2a75d17a032cac910619e9ccd30403aa0b01512fba09c186066e0f580abcde286efc4b015057bb775b455faf452581afd9d27af655916ec0800b280016800108000d800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7575172744) (instOfNatNat (nat_lit 7575172744))) (@OfNat.ofNat Nat (nat_lit 7575840192) (instOfNatNat (nat_lit 7575840192))) (@OfNat.ofNat Nat (nat_lit 679668530775955132440003975409793258399432163246310762443703933354518741870404663842845207488295370609862161801775116194454043013517783189515995493698140005208248674143640800145144968565105197158796582644017871073111679082315780211652405162296649341440620194783132732831784562590375949695804062755095810956992795655474139727177488764163232704797573911476630271777389665739739891779919760274786055874859937860327001277898386402415396668991907326950488647634603066141590353339201936298684757427285087298410025148367796217822122243265219453648563419083049147264696045351270768354118606369128528674364808671545792222747675488077082525826571442702137962162074778365937249645531334937424822352331143327333807804397486009701736055780185438018202672813659114250521444498533282944457033859711334400331991752533203292016956578826052371911276687630864298129805475653166667377967263182708329064128168966644435979297756676424430651144927440266624134171254380127343231764352795168858664311432282540501851194218019349185078644649130643777979100474564693876391963771852084962963478784076650656356871168829413123411635824000381789918450071582136897189444137760528958534536364049453563607597102330248175147304856092082552391559359034510220927045414790134774096186794209026695939972381700893895460062672267770616293792331183574953367124153281990780701592631826771544266663494820867515913370992478288661783199051256264909133278677219147131224588959262412356068530960629498711730514059211040567624316314802431150036595566805456614052173166066604785455278395955293386119823889496687756150283487259107811913431338560619255973710942496557659614167365925811798051389176979904683571257593022614611698209287053998473729436689901102972474976852833647207319850305018845056822530227905892843994396388358592456240206716005319964941787290417525512618797698773912580885644804896926363805268582429650012802010542408795053938381593333060667710460686836777107903799748246258535183152618402456829159315537073326843454494085742190826202200417289187784887803601265330682903407627388368499394549335317122359996453007870815074173068673211320977572583461859689743659454139440417509497321629899194883276456266096478218761776527124718036777987850343481150267332100378733855894236084545444588471411077737286363520218166302716148075535851024433679338011585954801436149600979588570073881546469473539762874560179513144285045638052910957470258090228040182204329312462632544342127245063412760275406467595679465789149394735243079268162712851991359721049853917364969975586163647039814440861747026232872950696119127813433138164340141413748772026919895184614269981512588382374399986159469743541850857400389555151181919230717144326520635093168168993208924358038660113152794109955982278598496281895067372434069589135727300169759373844960588931607920173965058606556238953776754695094241245104567401869586910656870298311065660552031194504722855707837554488287254939243527156836478825680414966044427812413759811529131007934465) (instOfNatNat (nat_lit 679668530775955132440003975409793258399432163246310762443703933354518741870404663842845207488295370609862161801775116194454043013517783189515995493698140005208248674143640800145144968565105197158796582644017871073111679082315780211652405162296649341440620194783132732831784562590375949695804062755095810956992795655474139727177488764163232704797573911476630271777389665739739891779919760274786055874859937860327001277898386402415396668991907326950488647634603066141590353339201936298684757427285087298410025148367796217822122243265219453648563419083049147264696045351270768354118606369128528674364808671545792222747675488077082525826571442702137962162074778365937249645531334937424822352331143327333807804397486009701736055780185438018202672813659114250521444498533282944457033859711334400331991752533203292016956578826052371911276687630864298129805475653166667377967263182708329064128168966644435979297756676424430651144927440266624134171254380127343231764352795168858664311432282540501851194218019349185078644649130643777979100474564693876391963771852084962963478784076650656356871168829413123411635824000381789918450071582136897189444137760528958534536364049453563607597102330248175147304856092082552391559359034510220927045414790134774096186794209026695939972381700893895460062672267770616293792331183574953367124153281990780701592631826771544266663494820867515913370992478288661783199051256264909133278677219147131224588959262412356068530960629498711730514059211040567624316314802431150036595566805456614052173166066604785455278395955293386119823889496687756150283487259107811913431338560619255973710942496557659614167365925811798051389176979904683571257593022614611698209287053998473729436689901102972474976852833647207319850305018845056822530227905892843994396388358592456240206716005319964941787290417525512618797698773912580885644804896926363805268582429650012802010542408795053938381593333060667710460686836777107903799748246258535183152618402456829159315537073326843454494085742190826202200417289187784887803601265330682903407627388368499394549335317122359996453007870815074173068673211320977572583461859689743659454139440417509497321629899194883276456266096478218761776527124718036777987850343481150267332100378733855894236084545444588471411077737286363520218166302716148075535851024433679338011585954801436149600979588570073881546469473539762874560179513144285045638052910957470258090228040182204329312462632544342127245063412760275406467595679465789149394735243079268162712851991359721049853917364969975586163647039814440861747026232872950696119127813433138164340141413748772026919895184614269981512588382374399986159469743541850857400389555151181919230717144326520635093168168993208924358038660113152794109955982278598496281895067372434069589135727300169759373844960588931607920173965058606556238953776754695094241245104567401869586910656870298311065660552031194504722855707837554488287254939243527156836478825680414966044427812413759811529131007934465)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece256_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece256_q852_oai
