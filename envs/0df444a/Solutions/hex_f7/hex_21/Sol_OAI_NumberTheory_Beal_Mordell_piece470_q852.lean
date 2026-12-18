-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece470_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:41:31.644128+00:00
-- url     : https://prove2.me/submissions/4433f347-8f8a-4bcf-bfba-80943ebc7097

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
private theorem piece470_q852_oai : Chunk 19262623752 19268549064 :=
  certify 0x60001e0000cf8a0f641307d0c974c65806ec35e7df0b823bacc500649ef7d3563ad6a465e5805b2bbd181a345a672732c0f79c09f0130a944dd88e055bef039f62c2329f252401db377e87a773f53f9648022bb2790bc6f990de71c0a9d92575fd8eff93a081445590a1e6e7b0292c500c759c8129bdfe88688a027f65442f8ab0ef0b0405ff27506cbcfb297e08191f8f83bc323f37610c0a2b5e6dacfd04168e080a001c2d9b901e54dc100d6c62f8009ad96d78200d51031b993ea264bf006763bf9cc28041d1f802f0576c5b3cb7d88e4c901e3b441f9938cccbf93920262c637f945e2f4cf4035f53be0f91b74e5586031df45bf13307f2e40252b056841a14e8b958e010529b79c8628ad409905565a6f81fcfb2fd96006dc64fb176f9475f776a057021a3f5f213181cdb7c69e743553a4bd8f8b932c01422dc85d7ef4dab73386881aeccdbe1feeb22dba606030301817a78f7ff166a212378431c01210b5b816ea15a91235e8814463d98c25a8e7934ad16af266221382014a13748f2034142786a6795b01f78fb867c477a1b7e494e682f37b22ec4c1003c0141ad65cb7f35f803d42282819d5d34c4192b4c0e3001ea6745d4da7428cf81a8cded648631f2c0bb6d2fa22cd461bdbb09483d255c3a751c0ddd37529261838277e01d4edd3308b6e61b61c2e6bdb007b53bdc6a5740971e88fd7f1786b66fad6473340fb94b582f9d15da1f81be50e5af0bc1e1d2403d412a6ef0145ba0f7d4563061c622fc0d07bea2b1830e3117e01ec49e369576597c0249ab540a8abfcc1b526a2cc642dbf42dde211b1c011792a918fd45b0009f000020d49858afcdaad6fb11c0e742a928efb566baa8607a8e2e3d842bae81bf02bd9e7ae545698db800b23bf4a70a562f2fc03dc74b3932703d5049e02aa802b74732aac78ecdbb8004d7ffff9352a1722325ab9189ae680f96c042341b4a1cab0c014ba150f7bb32ce3be6480c972a5191960db4ce7c9035bc2a56302fd2f4e618064c9607181dd28b90294a63bb4eb944e708a381ec45416e36d93e4afc0e2b17ecdc0028217e081a18c740116084645c100e6e0f5e33e905c7f3392011e147df8441cfae4096ff2858bf07af89e719601aee6b26d6853f00365cb03a4acce03e5c9fa1f18a0026ed9fa59818b13b0126d2a2093f0b328632d9a2018c9ad6ab30fd39bafdab2d3ed6bc9dd567e4d9a015bd46ff3e7e4263faa0bad70303649ec4c55865b7cfd668fd7add5e4c70cb2c060249cbbca395131e807a006962ba49b72b26cb51d903dfa5752c24c4997b87cfffa6d46bc7c7b45032d51e5f8c58d6a7206dd7e4e1d34d1a3eb040119b64f792b560656755bd532af8b2ed6b3405d0c951eb29d29ff0e281e07cb68770916cc06060781f2da1dc245b2f58180ec9b869ac7bacc98181bc92d70268aaea6f1ea1110cd11d3c8e0794fa30c9cccb75f3f002a30a068d8e04c095164e9802f1eb5a432c530d8e7fb15bdb0b5fb766492073c526bc2c6aac0d0217723bc722259d33d0bb2018135063987c8826f3fa6f186953d140025bfffea0adcfd50bd57c27d1f4b039d1e1261fbf3d6b3223802dce2152da70a93aaac901c7627419380bfc8767e5804dcbef15b45264a32d1c08004a80032800047fffe80004800028000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 19262623752) (instOfNatNat (nat_lit 19262623752))) (@OfNat.ofNat Nat (nat_lit 19268549064) (instOfNatNat (nat_lit 19268549064))) (@OfNat.ofNat Nat (nat_lit 2512997016472906372818086544873524737208563400841855048190411879010386840258312838438384787442395136210338068721046334410746888567570913824846070089824701582625924717448349341632321344697646755858388422300698740750190354417058402481660685508246809403574453825741086986626853920802908874929082100393998619561902213467580257002726122443570746900047057199533413371255688419770115451884719438724155743107968522817022488447530908686871875085359965801192565531448907236566874292525814903584653959172836111490553059038524658063319763847669106806645448087268335305802935709077732052128586789726983414196935540580018885207567837469805113862758518224887938712383637938098140725777665535123205423554745331954695009961656017354751860623416634415447190011132232291393483287824582826623370454009708579074948753597771122676830917217616546780312500596834428793076051781884277787672563148663594704600676099554029900432560291780506319281761313460555676898288312227171559350729888224820478609600597741039930534111445995190085332474386198868839766001556885584653055678279806248851662046584715222757185983878704196603396190834771225441226396630241469492747741257744662215874990337766177735761711449123706243748278341534219149390443154687232818385961523294143954316588652355603657922927555491319053810910013109241406624038069071433273852140018196885095901458246234400613279861315681183521083632672863793160765427832949257610382368122113462688878496110268202437913576681164430209164079817738552943920585513640618241289621704271787971172467198912710894802190362964998733899762282951254175851311650638266356189908585286990308547038591438182481885519035865301179663707866386797255174903838739613430425687467003949924668856275207866468703625082686405527348040699948870744480716574472075958355050775841427698259720031168046680959114184308151302809913064264193917694677655050684077605185654910235334928637042175422613288411239688444696211678458833466769506180609948334154460938549876502769854727469137378128692098238032786651683168659644718358325593142923331477399902642841908145156528430234891505510248287030267147322238265504436494555202934993071070982114336823584416726026980892378659101145976647873641475880799470244620276584231559698577656804722294202281801324809881374403435591368083089703395234923594095592106024158778459679149799196342430303187907922088434036983763765086335434631587706413363242505666486551519965583844305506791668566891033114369585801319553280909446313528278813699738464699108605121737013356923545265108401797355150551733668002299435688126764732935211385934535627700140878466915085302044988852460536572764912832462253904892915373427862134095090791930162198132774663621653910048114118200566118329617222997237976131185645997095201928802847385423336226940382147916180780305049141191779024949838818760080201201776234116603868869842406348801709513024395206048260250089343121096708) (instOfNatNat (nat_lit 2512997016472906372818086544873524737208563400841855048190411879010386840258312838438384787442395136210338068721046334410746888567570913824846070089824701582625924717448349341632321344697646755858388422300698740750190354417058402481660685508246809403574453825741086986626853920802908874929082100393998619561902213467580257002726122443570746900047057199533413371255688419770115451884719438724155743107968522817022488447530908686871875085359965801192565531448907236566874292525814903584653959172836111490553059038524658063319763847669106806645448087268335305802935709077732052128586789726983414196935540580018885207567837469805113862758518224887938712383637938098140725777665535123205423554745331954695009961656017354751860623416634415447190011132232291393483287824582826623370454009708579074948753597771122676830917217616546780312500596834428793076051781884277787672563148663594704600676099554029900432560291780506319281761313460555676898288312227171559350729888224820478609600597741039930534111445995190085332474386198868839766001556885584653055678279806248851662046584715222757185983878704196603396190834771225441226396630241469492747741257744662215874990337766177735761711449123706243748278341534219149390443154687232818385961523294143954316588652355603657922927555491319053810910013109241406624038069071433273852140018196885095901458246234400613279861315681183521083632672863793160765427832949257610382368122113462688878496110268202437913576681164430209164079817738552943920585513640618241289621704271787971172467198912710894802190362964998733899762282951254175851311650638266356189908585286990308547038591438182481885519035865301179663707866386797255174903838739613430425687467003949924668856275207866468703625082686405527348040699948870744480716574472075958355050775841427698259720031168046680959114184308151302809913064264193917694677655050684077605185654910235334928637042175422613288411239688444696211678458833466769506180609948334154460938549876502769854727469137378128692098238032786651683168659644718358325593142923331477399902642841908145156528430234891505510248287030267147322238265504436494555202934993071070982114336823584416726026980892378659101145976647873641475880799470244620276584231559698577656804722294202281801324809881374403435591368083089703395234923594095592106024158778459679149799196342430303187907922088434036983763765086335434631587706413363242505666486551519965583844305506791668566891033114369585801319553280909446313528278813699738464699108605121737013356923545265108401797355150551733668002299435688126764732935211385934535627700140878466915085302044988852460536572764912832462253904892915373427862134095090791930162198132774663621653910048114118200566118329617222997237976131185645997095201928802847385423336226940382147916180780305049141191779024949838818760080201201776234116603868869842406348801709513024395206048260250089343121096708)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece470_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece470_q852_oai
