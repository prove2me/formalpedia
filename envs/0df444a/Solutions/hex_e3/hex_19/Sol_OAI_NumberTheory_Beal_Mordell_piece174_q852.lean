-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece174_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:48.017823+00:00
-- url     : https://prove2.me/submissions/a92f7129-369e-4373-b4a0-b6b9a8f36db5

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
private theorem piece174_q852_oai : Chunk 3817953288 3818249500 :=
  certify 0x89e25dcf6a2bacc8b04013c4bb9ed4575991608036630c0d22326ca78189df76c022e0fee9ac7455a7c3d2b31db64af8dc02cc9022a596fd24aa599703d2b31db64af8dc02cc9001738afdf63555e742d41fc9ae700df90c027eba6c3905912fe9c39328830f19d1c0b749dd367b53135dd28e002ecb7ca5e7760b3b00b4e382a04a720c4cf21054ad81f7d4c17232ba14dbc20c612609e64b64b41baeaa806dba1e0a5a04bb81034ff5b196209ef16a4814f8b9c85074aae3339bd048f3235dba080ab93d51e48a7800127ffffa4b32e547b0cf0ee83b2681249785bcff69f2c40f74d023fb66a359d544b282c39a03bd7b2501c9f3bf2f1e73408dbd70b48b3249b789f2680dc9fa4501b02bf0b04c901f4be11da5bc33eab946581147b259b6df9da85eac900761484c1eb07efc80e3818875eff1a1d87ae7a4c901e1ad406d08ff3762d4658127a23363187d7a99bfc9009e62a83aa7bdfe81be3813ace43a88b49ee92edc900efcea6db984abe2c663819018aae5cb519b2af0c08235f0718cdf3dfb676480aea09782558387419b1c0b482d2a2189cd4c4de28117975595aeaa19aacc50222e0b50d4296c89738a01a3fba0be8154526a43020ea37562e3426d47b2380d18247b8afc5ff0cec5021287c13cd7848cde38a04542f51ed0cfddb29c303724b72b83ca6f197a05061cc9991ee95b44c3020d760b97997261688206cefff0d5bdba8ea788cb00cfae4704d359b9e5f806ab960abad8ca1f89612c088f560974ccddae5efa48046d4da5f2e018d0afc07a09e44ad731d4307f2e681728c67202de87d73e152c08f43577693ca021d7e05d3c372da1dc657e988cb004cd9ab863f01f35d80bc06caaffd97f8571e32c0283c2b71ed1953c8b2280f69f36b1eecca7024632c0bceef03f3aa6f86e01aa378def80afe1057f24052f54ef34bd782f760553cd4ed9de65521f6c7014af6b866b6328be5c99202df0837106832babb02be280e95bfa688db2e3802d31674479705bdcc450206e3f264bf6c1d77a0329298ef0d22d340b147020abe62bef23c2072011a427d794c7d5e88d1407536016fb3e0d0477e04a924beb0ad1119c4b140b7a06e60843926603a4181a4142cd91cec301ea90eedb0ec5a018ea5701b8ee252b3040c59cf8cdc337d238ad9e680c97fccd1ea2aad24d0c03d18242d4d0f10cbcbcc71ae03c8843364d984fee3c51e10ff5476b38e5c5e668189e1500a7eb5e062c100b40849d83083ebabe2a58157f171a6f2033eeec05910f152875c2f8a4231c62c80251d8174271530f95ff6ffee7882ab47cb92031e6d202330c17def04056531cc5e1717990fed4f2a8165767d62a4302cbcca7dfe1d9a1636f4572480da8ec598aa5933bfc100e13fa677cfcc4426b23804eea11b8a9c2176ec0a46b6e96f91d163e3a8e03a4f1b51c652dd1abf00d8f9eea69a716beefd207aa05d8e45a947242c3980182800418000680003800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3817953288) (instOfNatNat (nat_lit 3817953288))) (@OfNat.ofNat Nat (nat_lit 3818249500) (instOfNatNat (nat_lit 3818249500))) (@OfNat.ofNat Nat (nat_lit 24272661776847747806705349805671612761335299864891424575540840460113211839950812000126328523778816900290597220153503164138909724026822060879582099842023633502025735003974481467349379154984115300318153413241313955613815240067873530833347562196943279015053235387735324592337369921435282391362760382062148967916122901905228196153192301785215849816600836466943962501081286910364858719987814792290701405627928728845715030587773659775274720482485961973235047957618455758908747449297243125078801961987508166877483773775166280735177551482165395556452963970689719721623629889862375186697379986467866595912942686722092262952377813093639826163179229946191295861140875410295885511252792599507511332329552906268340145726504076081646519261325429812443126464235165612160706634078091129564133794473998551471377348295872600229553474186000251085366316802462000638336901439098386259876861430972056961331651687805606676243219248081775075127935062535443111415979495480696284611402420483322883372230465608337955205276996217036025098009578182539889475779527513836232766310677983791060155231374755055362782040697202242587363693875509061521788582116498090705527649280395850161478706362627555952300360549548301174264626521609365520741679390286286270296768202198490022945646286481830765858506368834549610255084655975024322499094320398440498668921946872214538419292322945016192951398132262550952488665452118186765090960372807160349494044030834080387523835426474686159263382637079134547130691270702380491611486959320352426281432682879375991320051718485149638958991499411788718691932925153291965463421565463439330943065933373850992990370534228400083433194122790901160318621268152170429574024380443452556493901733269794925166405208445351982774954704462379283873578621955664848780735439581442249082495888036560586084750482073879700658706528263090348240561822782780748711168463343717538636153322257940962143801936013917727260808387604091389319342381125040710708078638430088098295890113197455455633564729977990879680029270318025620401447467733220633705383930712748893211823251368661041240546005366015937049485958430375341196785210574278085468753410319942840484297821499937699016748365766038154466874353249652117807913846778913670704001665515906263160067075388820350701983520713888852088955982461067989436320442949043394828165827323601377863942923702588437295017231842706240312017562684798620187869165636935734821427238172310041524751714959445485967276409901083655454514887760515913752135560524725410615049416789100502444693626468197642134506595521222351834418501334070310634191624664270799927934666223309830406753829257216) (instOfNatNat (nat_lit 24272661776847747806705349805671612761335299864891424575540840460113211839950812000126328523778816900290597220153503164138909724026822060879582099842023633502025735003974481467349379154984115300318153413241313955613815240067873530833347562196943279015053235387735324592337369921435282391362760382062148967916122901905228196153192301785215849816600836466943962501081286910364858719987814792290701405627928728845715030587773659775274720482485961973235047957618455758908747449297243125078801961987508166877483773775166280735177551482165395556452963970689719721623629889862375186697379986467866595912942686722092262952377813093639826163179229946191295861140875410295885511252792599507511332329552906268340145726504076081646519261325429812443126464235165612160706634078091129564133794473998551471377348295872600229553474186000251085366316802462000638336901439098386259876861430972056961331651687805606676243219248081775075127935062535443111415979495480696284611402420483322883372230465608337955205276996217036025098009578182539889475779527513836232766310677983791060155231374755055362782040697202242587363693875509061521788582116498090705527649280395850161478706362627555952300360549548301174264626521609365520741679390286286270296768202198490022945646286481830765858506368834549610255084655975024322499094320398440498668921946872214538419292322945016192951398132262550952488665452118186765090960372807160349494044030834080387523835426474686159263382637079134547130691270702380491611486959320352426281432682879375991320051718485149638958991499411788718691932925153291965463421565463439330943065933373850992990370534228400083433194122790901160318621268152170429574024380443452556493901733269794925166405208445351982774954704462379283873578621955664848780735439581442249082495888036560586084750482073879700658706528263090348240561822782780748711168463343717538636153322257940962143801936013917727260808387604091389319342381125040710708078638430088098295890113197455455633564729977990879680029270318025620401447467733220633705383930712748893211823251368661041240546005366015937049485958430375341196785210574278085468753410319942840484297821499937699016748365766038154466874353249652117807913846778913670704001665515906263160067075388820350701983520713888852088955982461067989436320442949043394828165827323601377863942923702588437295017231842706240312017562684798620187869165636935734821427238172310041524751714959445485967276409901083655454514887760515913752135560524725410615049416789100502444693626468197642134506595521222351834418501334070310634191624664270799927934666223309830406753829257216)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece174_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece174_q852_oai
