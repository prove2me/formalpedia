-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece145_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:37.844766+00:00
-- url     : https://prove2.me/submissions/72af3a52-3c60-45f9-a8ee-3654ab19e593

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
private theorem piece145_q852_oai : Chunk 3812338860 3812597725 :=
  certify 0xe8b0d37973f0c1991040298e90a67db402e7607d93bbc05002ca6350403662a1de1da7ae016081c11e73ca5b518cc0b2aefd1c41e3aa63317e68157fbd8859d300185c1027c006d7c795dd8b3f8920354875512da79059bfdcb03a4abcc8256c12df7a064868790af48b9066cf4b00da210c89a771c7e7a01a985f683dd8ab46cb1240592c25380d09663dfb64816d4bf3ef3b63f353d026937746b29aad28f08e581846c7b85e9d52c83d035466263000e18a4eae3815f94db719ec0619216c9003feca5334ff73c7207ba7070bb97428dd443036940f002f8f0a05682055ad379b5f9d912e40d4363df6e804f15c815fa09666b1e93b180c5028ca8a043be02b25232ca781c1c96083f0837564fc064b270ae691d33479993ddae067089e446a23d6b6f2b7b91c7bbcd9ee1730e9a0795bbd97bfe10b93b01b85a7a830c50453f84e9a067f8691a2f7c2c3b7f1917774f063ca9cce480d4ee199b56e2a3c6fc086206d16faee29cba38e05763530f8976d98cf4091ce2262a75d8fbc54d66819bd27543bc34eed4f0c063d5350e09ead81f5559a88198f46f5eb1df86b8fd91a3906c9a29fb3b8d92047a336eff1332c349efeb3ccde9da24811e48176c687f7ff3e96a0fc062dd314510f7090e7c8e8a606044b0b6334018b6e9a2a94f1f3b04f0cd73a5814098a58c06ce30c6ec8a73be3d8fb7f64fa580d293596f09baae62b21bafd900e6a20d438585edb7accb4c2618381f6a5d7413c0bf28f4460f84586b42bab97a4b88282a70c0a2d078627baa8c0eb00d1b9b75bd508e390bd8084f4de76b1b0f5608ce5648a2009ab7ab81f07838207dc2acbc5b839a0353180e71a2996050ec1ef2738bc456ac30296a858b03eb629922ab869bef89a1d2a59f22b16bd67ada238b53bc475945cfcb12db205a5ee3fbca575903af67d9019a02b2fa3d5cb7ea2e75256451f2449eab99fa176a0ed2f4fe717244019a07b6c7cdc878eaed2a4d582f9f9f03e7178a055935282154dd66dbe66743375d01e9ec3fb11f11f1261d2d16b1e65727aaba0c77b085901f29ca5bdfe703a1d7f0c9533bc7b0f1a5fd4503f5ff582e7606e25d815b81325539fa30b6a282355cb4aac7fa7e08a4a011950d547154c119bdc632764d103999f7c3ed7fb61be8cdddccdbfb637e4b47024ecf8706c1c12749f815f69ecbdc6fbe92a43d294f31534ec3a74cf27bdb5b433b366a9349b2a3e75d62b540ad8d9c6eb9e2165d3c483fa9b94dd599a7140ccf75957499155a37e0552ae859899ee6f2307d340a8c2c1008b8537d77e052d6148007ce7101c91dac57b9450f2c749c20f7294ed0d1df07f008e9448351dcf5501af9afbf97063c69de9d61334272b8c2e5d7240caab89213a8e179ae08141167131e43b4b667b3edb599dba3d8f249eea01d845ed4c6496bb81a79af7de7f3095c0bf2dc7533eb4b5a7bfc442c605d1c563cd8f2c091e80e94ef9ba000f860636a73f5ac8f385a0e6b340326efb08160c886de814a9c56d6d5a98f211c4b3ee777d06595f367866f9d42ef5bbe4978f815a4b7c3d5701ae56ab7d957be5b789c22cf1d6f148ffb9c50307fadd1799abe2c1e181804e8f66dad6e144a3af3c0636c9c9e3be31fe798604dbf502e21a1413b40a842bdb87f7bcdb7974cca92e16c958d4d6fa553cecb38695cda7b6c0c936289d03c75b6df1cf6614ff4a7a5a5ec3021ea647d4dd8084fee8a05344f77abcdccc169b140a0ad71294b78dee2d06d42af1d4f8763daa92ac2e22ccac6970de7c81399ac74563deae07ec05ec87da86036fadf14ccc2c50f7de918a04cebec6bc1b3da5c2ecaa53aad528d8dd7355f7968203d8c9df454819edcf2fdd44e5501905dc07435183771fa790e134f8ff7bfa1c303da3d92fa9d4d05a48204fb161f547f3889f485ebc9dba853a61dbcc4875b0f25375b44e91453916715ea1d4bbd640489519bcdeeaf41c7f37bde37fca2883c14102977140ac91f85d08fb99aabfd0e1d233b8795e2c484beb5b171f04f97e6f6136bbc2a80d2391ebc4897bb4ebe914be7f3bad1c23d98604d6fcb6ce67eb0d4409428b661401fc0a64c2604e0279a363594a52c88c38883cc95df4d740a7c0a90f1340a05c7f9f995d185331f8776c502003d5ffffe0ff5fc95792e14e70a9204696b6d32c337dc2c94700f365edc1e6adfe982e381351ac9e679b9f1febd1c036aa55aff5ad5bdf6a8e0417414b48775f96b3592409022d6f5f352eb513a281258bb2c4ed319f5b9152c080193801417fff37fff0800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3812338860) (instOfNatNat (nat_lit 3812338860))) (@OfNat.ofNat Nat (nat_lit 3812597725) (instOfNatNat (nat_lit 3812597725))) (@OfNat.ofNat Nat (nat_lit 7591405455428344341341071566913666500463675753631499915031658806344117296271939448125195222939462174375226532099279420750878614737594430181293076136155225523575217619665637650212365559644848995967159150369422600561122831129581499586234125246695477358704803169331097152986030864264195239095937444698081317477816493149014644589414378103933980547012076881548761928149308798311944501521386041147275121739100755185975000583885395711151734940090580639750644597495275522228275976899928807094188729968072662829414764141823784481419102756478878183286200881773058682683345786070366387564271825936864597807752165928742123591044026343209495510260063397274611872123892007916439514328898728723975294408787056228675455799663029525252412612106744550972307425651207795617998693093410271266980108541253721091584709521453321147047651213328738194031226855561135982129231433346672032176255926192469283126838399861284990343257026850534338383522829223598236137572089639366668288867424856030884153993965918389557534923031993098070825037831646643043110712649028718666958596114378748783113117432929442575328701030692655314132748105850619271322674883165386416931102621580194925909470019852544503346742072570367493548964105070416817393882086967325701797188833356161188310338772211871668247956175564711172513602046388807548450399143517793749386900073945266381030279317075513513197491913887313556117632071687603590201533395621815757751270673087294060693908604723387459903179568943822645454734142035324525155463646808105060604057552370855851637511420120457927345417333251088672344798037531188614935552404827352659112338782496445192724311140051695551366527678951212208866921991437612353916082342472781971076514066697499316869030934670311829627627160437039771168202565678479359501077686441860205039144526063814927316494660832201361554085637617568033775683549422320228713867995760967856719273362128994275838024319525810740096809246888713568594244492359830112375639478838599142592419091347801045190722728718694341679752301878560851774653738508351296976125370972063910137137249290385936788207911918166947914026074037669550588406266922611736321277982757753752776947712239794569726950622772685983550142149092728305254355242054451490807033601238964115953498820755520290393810694291825453423827675464591213294065775854644649166658105149495772061228089778668318308848368868839544560289064753206097902070797760119749963819246647100673316743939224507716973596155456804110651188607648030076659065889619776335199502562062599514556369400085156414807099980916336672125985181065620947368448942681899780023705233073238545985366593024683235434720897716517822288159795002524536616322192294750277686931766191432320567678331473108383945440702575680596410910714993005220307483085779104839089899793236464341764738858039126004116883240842330419276523511177931091803286383435331881122874692240560019201374313020142804644876764642962030491970206533299018359266810170818585320948488420174780121540336776292196447396135230209970040821701838114736228966018172220360111862102769441211932871959291737098237266504759529289195204019037430733197895309954112984736838868846110652032815391371887499745999310546328480796151202285459396150576418547075552776595136507322703969068117528471556809849021112904708770400440581606113209039682264425215618122405063832500311231827897224201661477438512488152137193251466776820686599388567531366477656585701282123467552607039088234453277844532244370635777867816968152921553107658696093798416782292855901015183626446574616081229287451074388218757480260275116476763846115001982725984809078710183062159474343045161041683982853046563945069755433733487812582399169548658926523211884577412927452144077362947993680181192090414437445937358103577491065832223374376979179616237497509258036994531254758394206964477915012099766032571598403416433182261793183165068498205177734165808442906942756233516836010404654493890838144074378026858518288070912024286132282139361394829608371697513211560984576) (instOfNatNat (nat_lit 7591405455428344341341071566913666500463675753631499915031658806344117296271939448125195222939462174375226532099279420750878614737594430181293076136155225523575217619665637650212365559644848995967159150369422600561122831129581499586234125246695477358704803169331097152986030864264195239095937444698081317477816493149014644589414378103933980547012076881548761928149308798311944501521386041147275121739100755185975000583885395711151734940090580639750644597495275522228275976899928807094188729968072662829414764141823784481419102756478878183286200881773058682683345786070366387564271825936864597807752165928742123591044026343209495510260063397274611872123892007916439514328898728723975294408787056228675455799663029525252412612106744550972307425651207795617998693093410271266980108541253721091584709521453321147047651213328738194031226855561135982129231433346672032176255926192469283126838399861284990343257026850534338383522829223598236137572089639366668288867424856030884153993965918389557534923031993098070825037831646643043110712649028718666958596114378748783113117432929442575328701030692655314132748105850619271322674883165386416931102621580194925909470019852544503346742072570367493548964105070416817393882086967325701797188833356161188310338772211871668247956175564711172513602046388807548450399143517793749386900073945266381030279317075513513197491913887313556117632071687603590201533395621815757751270673087294060693908604723387459903179568943822645454734142035324525155463646808105060604057552370855851637511420120457927345417333251088672344798037531188614935552404827352659112338782496445192724311140051695551366527678951212208866921991437612353916082342472781971076514066697499316869030934670311829627627160437039771168202565678479359501077686441860205039144526063814927316494660832201361554085637617568033775683549422320228713867995760967856719273362128994275838024319525810740096809246888713568594244492359830112375639478838599142592419091347801045190722728718694341679752301878560851774653738508351296976125370972063910137137249290385936788207911918166947914026074037669550588406266922611736321277982757753752776947712239794569726950622772685983550142149092728305254355242054451490807033601238964115953498820755520290393810694291825453423827675464591213294065775854644649166658105149495772061228089778668318308848368868839544560289064753206097902070797760119749963819246647100673316743939224507716973596155456804110651188607648030076659065889619776335199502562062599514556369400085156414807099980916336672125985181065620947368448942681899780023705233073238545985366593024683235434720897716517822288159795002524536616322192294750277686931766191432320567678331473108383945440702575680596410910714993005220307483085779104839089899793236464341764738858039126004116883240842330419276523511177931091803286383435331881122874692240560019201374313020142804644876764642962030491970206533299018359266810170818585320948488420174780121540336776292196447396135230209970040821701838114736228966018172220360111862102769441211932871959291737098237266504759529289195204019037430733197895309954112984736838868846110652032815391371887499745999310546328480796151202285459396150576418547075552776595136507322703969068117528471556809849021112904708770400440581606113209039682264425215618122405063832500311231827897224201661477438512488152137193251466776820686599388567531366477656585701282123467552607039088234453277844532244370635777867816968152921553107658696093798416782292855901015183626446574616081229287451074388218757480260275116476763846115001982725984809078710183062159474343045161041683982853046563945069755433733487812582399169548658926523211884577412927452144077362947993680181192090414437445937358103577491065832223374376979179616237497509258036994531254758394206964477915012099766032571598403416433182261793183165068498205177734165808442906942756233516836010404654493890838144074378026858518288070912024286132282139361394829608371697513211560984576)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece145_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece145_q852_oai
