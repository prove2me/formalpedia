-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece288_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:35:16.377762+00:00
-- url     : https://prove2.me/submissions/31c04ead-57fc-4c2a-adc5-842312cb3283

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
private theorem piece288_q852_oai : Chunk 7714048068 7714071972 :=
  certify 0x24fa3ba60507b13ba8cb2c07193630ebd4d97c77e079b3270d61bab57bb0173501aaaa5c43e5d817937971be9493e1bd023bdb34aa4762d635f80f28224f8ba5cdf896c50028284552f1c7817207650be91e7c266a017140681a177d03170a6de80aedb792a47a9a76bd0236e66654806a1457a05ac7092bdd8d592e40d25bdd0abdb28dd760682bfddce12560b46f140e3158857c96d0d5c812a33d4e6d6a55eae671c060a255e710286778015ac9ae054959355f5294eb6ff14e4c38fa3ba4db80a30370f19e362af6f855a7f6c034f02897e26c565facff1d7bb6a0cdedc8473403a742a91b2db705c7e5d363d6e00b9acc07f7aa2eda821ff2478606ddb9455a934ab3009ca21c53782f40df78a04b662e83d8e905561c30128f504ad75bf0dfd9b29a203a7ed069eb49e6d3c6fc4759bca04afb02999602676215bf4769cce234183d700ab9fdd847564edb7851492664abd165e7bec90156f8ad6bad5b8a6fc613a2063fd7852b5106eb6f3093c846b9036d30d3359a02c9cb15ec14f6d2aac3ecf032a457ac105557b7dcd06b56d5d6c505bc9015f71c5d81a8caf93f9be780a4ae41754d8cacba22e6db2eb0ad1da6f0e480cdbbab97573e202ec055e2b8ba4aaa8704e2cd9e07797b2649a42b3b717f1db7af922caced8e06dc418a4d1c6c0cbb01645e1b37dd388de2b727a20386db729b72532d396a528743412606b7e080e0503204f8ca58e7f61c6f434d3a50e0a72568c7011fa781be8b79d0c28f76781a01d41617763acb77a563912b4f9ada0586025237c98825a850162994d302821fea8db2a9596ffeb328c405fd78b2fc046c783296ffbdd046080eab1b492da4de523b1b7ab48076154af9a060d148cfa0cd5b9c704050fd6b9942b729fce6cd9e04b53d7f5f06135b6fd4fc68fd92d574f1902ffa205b6e2f425195aed95ce02ede6dc1415eabe581bb36069a1dd9ae48c1014bdfce1ebf2add0f8085eb6d81039c5aaead70cb4f943bd6f046b5aa660e7e5812742c28ec49ab0d0ad3944b74c4b2668b592049ac3f46d51a9c4c1c3013a27dc8955eff7762ad9a0580e3ed724ceb33b06039adb66c81c6c6e48122754555f80083aec05b78fe2f34576c43d164805dc60571aa4cc4c899f88d689dc55f809ef17f8a786f18abd01760054e3f41460515db9a061d730a2afa6c4e0a55a15695fe6b718a00856a5ea632b06d405557781353f748bca62811f73fa3d511acbf6f244f60601ac2131ce581fd72146543441d12fc027591d98ba733e376024300360da967932c78f0cd7005b8ada823aad774a841b33e151b0abebe32c0c8acb82f7c7557d37d99fca9330e1c3b140cba52e9ce2f05e3de80a52e7d3cf9a9cddc670fdd502715c7ca3f9d045b7ab5b491186e88caf1b0cfd101c7996d5fae2361a2534480eb1563eb2b040de4eaf0f3d66cc1e336c76939ef7015cf024e10a5abf1f4e65d80b57692ca9a21c5f6e23cd018927696a7d6c569e9e7a46bbd5d4492e403bf20d87505455ea059ea24efdd724c90265fdbd8a1dab620241e76c21b64da5cfa83cf0265fdbd8a1dab61c2568a003b0180a9470406fc0d2c63d251d1d61732ca522b53680cd0352970ea88c32bf12e63809fac4de3156914421332c039efd5a3a64a365ea7eb1378c55a451084ccb0252186522f2c161a21fbe096be6620b700a4a4d851413c4a02d7154c449205ec701aff986b5fb72ac37a073a4906ad4ea7cf3bbcdbf56ee57dcf3b0cbf50c409ce891e078e4364f27b68eb74c0ebc3410962925873ce07e7bcea75ed7c0fc9b949af9e864bab692c48ab0832e58e72e1f031c00223c4c535e56638c11f66ce392e1e6ffea056220bc6b25a24fd66361bb3032426246ad14980c6225350239dca131c0c05323fc72dc394de81e7016dcd62c3a32ed4aed1efcb17fcc8540b1048acc6fcdcb510abcb9a2d89d8d503f59386242ec1d977d1dd573f52b1bbb6a69ad1efcb17fcc8540b1048acc98554b6b0aba836bd56cd00037297b905369fac07922d45c4616c18fb186458325ca8d7c47c01aadede585509c103052bf524f4a80c04060203010181d6050f910b077ed026acc80a30fa37d9afeb46581f240405b63e1e1dd5926fec325d8cf00f695576f4fd9b68d7592010525864804402343040f587bf89cb76d8376c5ff7ec2ea28bc7e8206a6e170b59ad53fe8d5691f468fc477a607ba03f76a49aa7778b6e3fea8ffc756eb1a59c11595a4843faffbe07c2f17b1e53650443ad578e9c03d3368814e52d74e011fecb6ce8f5397ff4933889e79e81b7636341820e09dccb951a876f35788abd0582014f85e77ca2d331f233614744f627988fd4ae25f815267629e346a1dbcd5e22af41608053e179df28a8800477fffe7fffd7fffb80002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7714048068) (instOfNatNat (nat_lit 7714048068))) (@OfNat.ofNat Nat (nat_lit 7714071972) (instOfNatNat (nat_lit 7714071972))) (@OfNat.ofNat Nat (nat_lit 23639452959129591671315720116140876866575463440689218229956213122319418086022970844146625444107389402016383179860048103616220150967059977139022825188393112264479143998809715993122381055636041646898851733343438828308375796327025865888596820593045078034526806096258592992772681973948989199022941786960888485054001023452149849209962401790584980229090762007157368034638756722801497860030776554949800509668836605536900236045922837084768964267417071669813256377162449455827215120092924993944099971431549187974056761619927910138008435789637533614850919809938985270209371854726221033226159847404260558548565218918266724968583178084820220312656429925270851956245362051371881578379263934295157337513202149581957978505037485046566605001399302721354083472675893362725028140440508874059621508865126751955026680163402108460008618320211540785816033687279303889488798219685101731606806699336063342059801329840893598194600002591925785307614339782939405646093074794708639787885211246850608993746168734732818087572681426234951137109105164103864060272704801382032498454363965570048026226215746586060247117214461842291931754553344792467844231493412376290861938520417266432673210359125398171087342886835032871375175486501780459389570942794044289190200976938138678541104371412870023874861295256868993854654607908400888368938703350225635765155068652966616449676803010594741158253806666517311181786015616175097633218785410893245544217145636718105390402908694834875554809702622032626266795279219249565507691853030478520592670982723352146396176047861470768283799661516940893289080820003225149331411509134309323316574722185584413457346355473671796175743361590432401250327204894279657995497338743599959779352053988809159056617850719938001481385125926630504195427169189402834580416010782621596911139921733746755864794731756119070466634710481247010615273271265073158918938313973775767461891431100528635993167182022701526158848248206233341300856585259480340132042194411353936746928553144712301455299255554007782186991238312218576639743422688338446415661409409423273715563464777134695365314183651556564797569041681236193974115171138380461409732286876621030311768486335951029892574591251317854590512715778273691234620252644165384490767739501524256791157737294370750699115042526179255741520988015726997514004865580437629872505428502111011497072497823381055906905962786893720332092621968946075536968984028427786142430792956655703334351306396021661380072635572353270496726683401492742266062880017483167697306087743338505179065244406476152493527993971050801177591564182298315248744503838351799083335068111120041974095246372410656397819057575981625647309098768316915810579750583854512392788784298786472476389079225219737110148737770550145521259012833087862048769472938687824886790502987511033203369810995825163056527700584039384356133014812946367990324542171579995807165334642172461445852059173449244507629719228477863177168252518258609115703276188018208810219214963395553876620185897316659606738781600379747076861183932455620533666892958489252318672045640877986859190267465193323064000894604944556855793099312510399706277416514083568051271119865154006521307926923675334899116761637256223138374581025020739552611868456933501170608292778336102785185554929059625438265253648638255090337381924534380444779354283621113708633266268730531168720516207958205735825659182109099947503646033478676923249757907194688357703699904853014776131131889620209789318230380367988621949263760456556773921235756934650149917343199491709768709111192609898883727288848738782597850629962185028510768404347225158312233536808176258149397593635778249366975011580696455389476308123423316331565200077784077902249549825703982289387431523700642590263240265259686805411970828971639683151051637162745238086528480608072589024314053015938543300140216681447191328804284910486326998024132723545914743544320180642506116670492329960340805701440803751146495345135737166077776569736879087294330112555762893504297755600251985155336649755318860815852556388147133726358279983927196160448722337113651695808376208750284222236090288520488134331386926233641215598506978437193087231282828926715117227425140503193167707515404111488659585139998721) (instOfNatNat (nat_lit 23639452959129591671315720116140876866575463440689218229956213122319418086022970844146625444107389402016383179860048103616220150967059977139022825188393112264479143998809715993122381055636041646898851733343438828308375796327025865888596820593045078034526806096258592992772681973948989199022941786960888485054001023452149849209962401790584980229090762007157368034638756722801497860030776554949800509668836605536900236045922837084768964267417071669813256377162449455827215120092924993944099971431549187974056761619927910138008435789637533614850919809938985270209371854726221033226159847404260558548565218918266724968583178084820220312656429925270851956245362051371881578379263934295157337513202149581957978505037485046566605001399302721354083472675893362725028140440508874059621508865126751955026680163402108460008618320211540785816033687279303889488798219685101731606806699336063342059801329840893598194600002591925785307614339782939405646093074794708639787885211246850608993746168734732818087572681426234951137109105164103864060272704801382032498454363965570048026226215746586060247117214461842291931754553344792467844231493412376290861938520417266432673210359125398171087342886835032871375175486501780459389570942794044289190200976938138678541104371412870023874861295256868993854654607908400888368938703350225635765155068652966616449676803010594741158253806666517311181786015616175097633218785410893245544217145636718105390402908694834875554809702622032626266795279219249565507691853030478520592670982723352146396176047861470768283799661516940893289080820003225149331411509134309323316574722185584413457346355473671796175743361590432401250327204894279657995497338743599959779352053988809159056617850719938001481385125926630504195427169189402834580416010782621596911139921733746755864794731756119070466634710481247010615273271265073158918938313973775767461891431100528635993167182022701526158848248206233341300856585259480340132042194411353936746928553144712301455299255554007782186991238312218576639743422688338446415661409409423273715563464777134695365314183651556564797569041681236193974115171138380461409732286876621030311768486335951029892574591251317854590512715778273691234620252644165384490767739501524256791157737294370750699115042526179255741520988015726997514004865580437629872505428502111011497072497823381055906905962786893720332092621968946075536968984028427786142430792956655703334351306396021661380072635572353270496726683401492742266062880017483167697306087743338505179065244406476152493527993971050801177591564182298315248744503838351799083335068111120041974095246372410656397819057575981625647309098768316915810579750583854512392788784298786472476389079225219737110148737770550145521259012833087862048769472938687824886790502987511033203369810995825163056527700584039384356133014812946367990324542171579995807165334642172461445852059173449244507629719228477863177168252518258609115703276188018208810219214963395553876620185897316659606738781600379747076861183932455620533666892958489252318672045640877986859190267465193323064000894604944556855793099312510399706277416514083568051271119865154006521307926923675334899116761637256223138374581025020739552611868456933501170608292778336102785185554929059625438265253648638255090337381924534380444779354283621113708633266268730531168720516207958205735825659182109099947503646033478676923249757907194688357703699904853014776131131889620209789318230380367988621949263760456556773921235756934650149917343199491709768709111192609898883727288848738782597850629962185028510768404347225158312233536808176258149397593635778249366975011580696455389476308123423316331565200077784077902249549825703982289387431523700642590263240265259686805411970828971639683151051637162745238086528480608072589024314053015938543300140216681447191328804284910486326998024132723545914743544320180642506116670492329960340805701440803751146495345135737166077776569736879087294330112555762893504297755600251985155336649755318860815852556388147133726358279983927196160448722337113651695808376208750284222236090288520488134331386926233641215598506978437193087231282828926715117227425140503193167707515404111488659585139998721)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece288_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece288_q852_oai
