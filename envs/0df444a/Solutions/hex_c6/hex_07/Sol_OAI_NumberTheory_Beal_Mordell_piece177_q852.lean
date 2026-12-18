-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece177_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:52.130591+00:00
-- url     : https://prove2.me/submissions/041d32e1-938b-461b-8e6c-b0e692ee1d31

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
private theorem piece177_q852_oai : Chunk 3818640141 3818856448 :=
  certify 0x30beda9c7b1c0eb9bf51c04732b6c743b12e27601b6ced074d9c83df0a1a65540f04c0cbfb4ec987655d96de88f6c16a00bb2c0a47f9c67e71a3213a0808bfc3392de20ad9e4852c0f5bf0a5fc87fbe6e0612ddbf55cf11592a94701670a1df7a4cfcb75f805370a388b1bbfeb7151eb35c05ec58cf08a04b5a7abf77ab3aa62757375d32c062a427bacaf2b067a080b24e63a9fd779b553252c0604d4f9bd8afef1a7e0148e42af173ea43b6d39e15702082047d51b3977ad52bf737bce2c1723a52c05997b653ed294215e804b4509c5b1f616358bdfdd502307d2bf483ee669c94991b48fc410e3e574701e0090827bba6e089f806036c5223bbb0cd97953510154874dcd9816669ce986fc2d493363c85040c230f66f763349ede804b734c33d5ce7c64a94d51031797a3b131429971549f861c748ba740b45018f28ed56541034b9f80f40dd6869832f0bdd5490156f6738a48ab99802cdf7e354f7e96c2ab74d0156f6738a48ab9970855b125ca995027a4c5015310ef1d2f4a8507a02703504d3c62abecb5140ecdf79bca08698807e1e49df18daa5974100cdb81cf42421cf7201e28526daee0ce36f60cf440318c1204af4e586c419d8e4b0d4de7f84c52c08f75d8d7f18347477a2803f37a662533b4d5cb859a3590323c01fb04490759d7e1a53c6c0575dc194e254d00d6cc84b7b78976f096393b6c36276db623d3c07616c1dcb51a3c93586018673807e24f1efd862ecb25b03104eacf1fcb482dd7c769bd02740f8f2626bcb3c0807dbd76faf5586a24950c4293b3b6bcfc02ccda1e0eb4c5dacf6bace6c8183bc60982009e538fa3464b0062d974ca9f802b614c55b9ab388689ad51019f757c58b62b549d790f95bab0ea482456cd9cd007afaed8605dab5b8074a39e05b5a9daf510c01ebebb618176ad6de9995d36caf7656ab0009340302a6cd94ee55d9fb7f8865d0e9738d3f00ee33655fc7ac902b898b56b20565c568ea825b736f5831eb2434df28af58200ab5f6089172946d808bbd3004e5f947cd861b5b777decbe507ef9fed02d1c095101a51d96eff527e0170b3f1cccb6c0fc840c4d54038b7d85aa6957a6dd9d7c32c9335b110f7ced340ec2d432f7bc96639cfc0c9de15b53edd450370e5af003822998079b7f8de6a29c30c188aed5c0dc396bc00e08a65e937e1f99dd6789c296fd3407f0e91853cf65d8f257b768aae4791715c70379711e8900e3e4dd8001a5bf6c989a9c98f249021b6859458593769e0e0ba05614d84b9cd7bcb01d105a718ba5598a83014180a0bdee7c367e08a0b7a7600b84ee7d119b00fe8a65df5700082c4ea2b561d9745805bfc6a6c1aee03f753c0ff099812c2fe6215a0807a99e4ce21597fd3d0041db2b2e3457243cd3f1fab8165c8c6d6a250ccba2de143ac344273deda8e0350f2bb04614b2fe5e7cee3e0ac08d3f426680558a11856d778cc01e8a95671dd216ba3a76aa60156284615b5de32e4962fb94cce887227dfe9a05a08d19b738ec10d304088c0c9f2efcb98b76009e9212faa9e72deffc54f033c3b339dd2dfd96e6eaa247f194741bc7132c0659fd722b2c5579d9ea5dc7e671a3b035240a5001f7e779925c64a2802f7424f93333234ec008020d7d01388a8d34a69e060450c652711932e0498bd0de674d31fa820609e9b46cf72ab8fbb231324d1ed39022a9a03b7f2036db87b45fbf1405c0fad4c0e96f65c8069562f905b1c80e2a1805100a95b4ab9787e61c9c47a4e814360fe7698cb00c1808769dd555cec3f5f1f0cd75c714152c045e79f277e3afc4628600674b2018bfc83062a9256d64031076b6c844539a7e58a6c6b8298be854211fd4c08573a6ea161ce65c1548397f0c614401ebd2402e4d987faf945c2aed2bc09073574b7a32c03eff1b6149b43170fbcb131b60527e27879badfcfbafcb2945eaa7a0fd991578ce9818a5c1b7f71a730e1772edf528d8165a9a8e9a051e3c41e4493c53700f13f3c7d1d8338cbc769aaa01163e1cbb2852ee600141ffffc534d1391e0a537eda09204dfcdcd92d5248ac8facb01a703a59a48e528c093e5800d786f588223128a7f1c0801818012c8000880005800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3818640141) (instOfNatNat (nat_lit 3818640141))) (@OfNat.ofNat Nat (nat_lit 3818856448) (instOfNatNat (nat_lit 3818856448))) (@OfNat.ofNat Nat (nat_lit 148416499411749694502618831399134728343209223790522378695802983959994941944530752673737524451824341488095952625130420955618702801455257733706602548267361873180332092285518160593573926442949275189692683304118095974003970322078778412326085819493496062019365219375359387395283330096687668327161536769775497151523415724000780792460671075753738080244933128829261326819966518546994616651169288522722868511455846094499162523550133282730901716628076742807558732208295758217240761822215394757363842834825838905694441613450973928662311379615928161475475103971036678608093505936830387301627882087343099848571858324045480032691920220767305612313896046060747244135859233205743724314133400004413859724896092063808702978516555892810988530892140813467550500069492991592410784562116138623394487742929462325102530636675044265758001010512358939145211536808233555598090575735591585228332114756198473466310242619379717383935797163736300911832432563343980510693319278807480876665775943034304107283523040294394721901672339437264315505984788120513303778671321466316284825434108603589102444904941342275385619157592260511636306549979501310299449067675658577569073298478543589042859068293406688217740140708887918957276669411774045963364243137059310943200451609503061823112118175822421962579920809869997046095270204652645691695341378335704245549210946133755430413108829001573056361016677616102069264988236145567620427194950390282152953729448566298112324234177811012535575866901119186682386263652378614109231426487859206470142499826805304523482315570612555139808113841602141499876617096878833182064684304170921935983820904355248364212216292835682757154438899287126698692706752497993115586911584920217218374796281598707673901782950207941173120805480194163784581467080678385413100323176992865424968542696040924739247499338675536031062011850099311183107504671589216803896661970282127671663526977066722605560014227520034815249905582080123440796567197600722622649420682822880942795222858600096915584376705368702178700122545588952568428763591717465137327178554361072825641061803478658704642053025137312069842264572904412079793354546700980853221169092310934888442168945124240005424744755670637089599586976429925569102504519855758891352285563049164804469552799394152817404236175939850582696346428210770051247760774020855144899091675663068125779787356960247246900580627038819480092271719731943580920925260514661072445203906493811158902244030199173654542451415197389263862413860058329298390449074783294419437392019946487734801860412522813208189388265645845160443665571369201427450950658349443458028097896121361488051764659373709080996284284273908668280294706195505384585330333978842631618623024138097102592617948404251438496232493095731137655336603297095527848661167590958297236111857791922154460786759594030177174840645350655609311209225724255510152210486172938934256666805645228319462378415720435940780857495126447853919736149419421728428595614055354824244200806032833619300594335700361618783002345683298459349156163130407163764525774476555195300620236465889382282587984588618873415359961119206726596868251720830592117354472364425302743220122120875735340705746168900108844639033699383608068306833761994466709915773180289261414061961439084387636846774878579285401304662970061420383774437081818868517544497376089724618404802270298289926956685563632421094294767215761127740058127577540704394265176275998600803952452511286271830842394673278162374221718666144850647561663892140297690147755147059197130004256413544908210185904792125151966448898055118952426280814631022237267284032671969407822873259608632852296825371180194566135124192612281806484898159895582453498673641713591676997101882441728) (instOfNatNat (nat_lit 148416499411749694502618831399134728343209223790522378695802983959994941944530752673737524451824341488095952625130420955618702801455257733706602548267361873180332092285518160593573926442949275189692683304118095974003970322078778412326085819493496062019365219375359387395283330096687668327161536769775497151523415724000780792460671075753738080244933128829261326819966518546994616651169288522722868511455846094499162523550133282730901716628076742807558732208295758217240761822215394757363842834825838905694441613450973928662311379615928161475475103971036678608093505936830387301627882087343099848571858324045480032691920220767305612313896046060747244135859233205743724314133400004413859724896092063808702978516555892810988530892140813467550500069492991592410784562116138623394487742929462325102530636675044265758001010512358939145211536808233555598090575735591585228332114756198473466310242619379717383935797163736300911832432563343980510693319278807480876665775943034304107283523040294394721901672339437264315505984788120513303778671321466316284825434108603589102444904941342275385619157592260511636306549979501310299449067675658577569073298478543589042859068293406688217740140708887918957276669411774045963364243137059310943200451609503061823112118175822421962579920809869997046095270204652645691695341378335704245549210946133755430413108829001573056361016677616102069264988236145567620427194950390282152953729448566298112324234177811012535575866901119186682386263652378614109231426487859206470142499826805304523482315570612555139808113841602141499876617096878833182064684304170921935983820904355248364212216292835682757154438899287126698692706752497993115586911584920217218374796281598707673901782950207941173120805480194163784581467080678385413100323176992865424968542696040924739247499338675536031062011850099311183107504671589216803896661970282127671663526977066722605560014227520034815249905582080123440796567197600722622649420682822880942795222858600096915584376705368702178700122545588952568428763591717465137327178554361072825641061803478658704642053025137312069842264572904412079793354546700980853221169092310934888442168945124240005424744755670637089599586976429925569102504519855758891352285563049164804469552799394152817404236175939850582696346428210770051247760774020855144899091675663068125779787356960247246900580627038819480092271719731943580920925260514661072445203906493811158902244030199173654542451415197389263862413860058329298390449074783294419437392019946487734801860412522813208189388265645845160443665571369201427450950658349443458028097896121361488051764659373709080996284284273908668280294706195505384585330333978842631618623024138097102592617948404251438496232493095731137655336603297095527848661167590958297236111857791922154460786759594030177174840645350655609311209225724255510152210486172938934256666805645228319462378415720435940780857495126447853919736149419421728428595614055354824244200806032833619300594335700361618783002345683298459349156163130407163764525774476555195300620236465889382282587984588618873415359961119206726596868251720830592117354472364425302743220122120875735340705746168900108844639033699383608068306833761994466709915773180289261414061961439084387636846774878579285401304662970061420383774437081818868517544497376089724618404802270298289926956685563632421094294767215761127740058127577540704394265176275998600803952452511286271830842394673278162374221718666144850647561663892140297690147755147059197130004256413544908210185904792125151966448898055118952426280814631022237267284032671969407822873259608632852296825371180194566135124192612281806484898159895582453498673641713591676997101882441728)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece177_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece177_q852_oai
