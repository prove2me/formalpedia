-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece232_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:44.323799+00:00
-- url     : https://prove2.me/submissions/249b6d14-a9cf-4545-8406-e74e07fca3b2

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
private theorem piece232_q852_oai : Chunk 7562547868 7562601628 :=
  certify 0x43579abbcdb2c9fc7a00f64d2c71e377e4e40fd6a9966935f91a4e0818334dbc0482d8ed6f0c07c79c8e3f32b05c5e81714c465a9c402339032f945607041cd61621807a42f09b9460303d70c08b486101e598db7128604809459384b0e253b01e2909cbba8781d182181c4d36092f2a45672fc0acbd86f6bb375b2760694844a60d09a78930408fa6fc259bfadf542272680f9db33d65aeab06ec0c2fb0ed906f0861181896058600948a70e5efcb040c301657feed4909c8029a701eba0cadb503620593576b5db625866581e9c416f8b5945aa650c0993120b9c184eda81d30c2d9e7b620a4d0d1c04c3f3031cda001182c2480ac19acc73df124e0fc0d72ae5183332651d7e061595096bcb3c893b01a108b20edabab3c7a0090a2d192e18a7abb03433b1b656c650cbde692048476f358a730a0c45b240c1050e036b118d21e81ba2e05347ed3bcf2f11c0940fec62c2138cc39b79606b291447770629b7037a8f7925e72d6db815a99288ecece09e3d016741e06c715846dd8181919632022903850c1936f2df39889e38185569d404073702a045034c76b9170d06d81d816bc14e8768643825f450301e187ba24376c9d8147767eb0767e8947631c04c299f0c699d9bb582491cae02969a80ffbedc08e3f452048daa8efb4b9c9f84eac815af03e4d1be1d9eebed080021f1a87026e0263ddcafb506b459df670cd703b4dd8e35ab0f45b7f6bbeb46b63561400245013c73d929c7394cfe356a0ab2017a9ae69c0e453b6fb07dd41d4de20a351c00a781cab2cf7ea98aab13d01796b1d78ec85f207e199a077f6c083681fcf8f90405f6ff43fe7843023c3758cec819bc9ff2302bfa8dbd31d7d6783e6029dcc67268155a45bc7eabec16b90c051f9803c1c328612178e029ccb08d8cbb5a13b17427540d3c246c38f3d679de388925facb7949a3490159b792bc1ea61baf2b7a7813b18027c961d9cdba1865edd1b7973d86508e02766f9daeb78eb97ab6285301870593e011141979391b66048d62786eb972c078021ca784c76239e81fa2548d1938d01c9fb49020dccedf60a6a2039f8091f12be11f7648a68d94d039fdb61dfe2ad269ce720f647c01f085369b240c7885241610871697e064c5b7b4ec25848ec2924059017e7df68ffd1c80b35524878b32ab6de2693c0c6eda665ca35c65d1c1c7cd0215439bf54c700d924de1c4c53bbdd818a95d967b455155fdb1c05bb00b644b31f8e3b0895aa816ae8998b7aeb30e582c065fb80fdc2c62180912ffba5bb53c7d8f51c0fae4db6b75e85da8de4c4ff400152bee91b3401fe2e96f3c13f599e808b856683793f4de344502ae726f8005e3996b84673c454fb9c4b8b4502de34cffb006209b8119e786d7263e85202aecd03422af873711e99ea2180af640e4f833aad097b653c06729690c3a2a405c7a8857843f59d31cc5c1db3c01f2042b8652166975771581d45e604a410174436e19ed87dffcd1992981767cd25bd4917238eeaca6c2ce9dd1d779f80a4244abb14f5873902e43fe7c0fd019975d727646c62211ac1145019cfbe38e12588cdd80a013f9945dc398aa8812c0315534bb84d557f4ef9c659a204240f40541253609aad425056dc282c808915c3370125c0dbf5cfbec32761895168c096037f35c4ab092ec5b827fcde7d3d6388602716ec141217c3baef9fdd30324d303b73ef2b19d78b96c0bfc74354d2510f2c04fedfd402925dc7c310c10330fd99852d3c07eae800d838b059c80b7a10b2312713123c6d6455c0fe20ea41692769cdd680f78cc4cd4fc0fe20ea4169257dea338396e4deb5a9d1c0c0d7e21abb149600e0807c701ac192fc8232e6d914c0c654397a20a95dc2ec8b2e0504b02b81c3032c0b2ef09a65977df65e09778c3a9bc3d240e65b28c99377cefac175dd3b7d15ffeae8f34c214fd86153b96580cd8334f1d0cfee2310b2017c0b7d4b69be56e3fc1c5198b3de727b95a572a751049d415e3721e2ce463a90795d38fa5ca54eac7d5a2057d8fc18459132d37ccfcc78a76eaab23ba2dd236ff0bcf2133ba0487cd4ef335fd2576052565b2224928c4f138e95a95c4ab0f5a6818dfaf0519c56733902ef841c65c1c96d481149aab080c235de755099352d1d1ad5718503ef72c870317aa680d62cdbd41ce44cbbbded362b597e020ce68f0a0e3a136a26c423fa90f554d0e9fa733f18a8a03364facda492a80076800157fffa7fff8800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7562547868) (instOfNatNat (nat_lit 7562547868))) (@OfNat.ofNat Nat (nat_lit 7562601628) (instOfNatNat (nat_lit 7562601628))) (@OfNat.ofNat Nat (nat_lit 303578866650184733544723753467630767535141562129690401420671408259060134924419490405024813674432909699302706324265428098400060334595450348030464743806928668266156885422683222704677022286612290070742688452983289947834929238223763617739062460945554581365959829206871537860178285738355753664511179375155971282241577726890710874990906527229434648445264166202792423619792488389075969077169071249171241912476784301143777097305310395516705333019482093010918616133180919752307339599143868021119381907288495159595403673908489917993887781161179494344468581939787402101393117494868782815816480761656452143441766685040957506627233863976981779095954541380165746902942732752060065888713940568634225289437407509112615872105042649361441981403102717589981096927408388550607143651982514069970544550830363094844139366272454200522247260045049908765295510353496327067432408367375398742878453470833543509344627644108528651214943389288814435721472552774610334285415768444452929736839003389253713124659926745151926708989352787476932307688805317508369250753983855788093867482934792294588041007277073547016263010521164922335419345769904587890520385347100698268812279815695519039303658110649228062739214884032094784880251672174321423076992086375247049586670960970529390696642358297903473109738068994443653419886976006103895883173302251576963163089023266813965627086649756544380331004207508811835741373671143178438279045819686577426484486572475911350163271690724756966687020662818107309324703541752815930630348467319046717765131723420581484113871528045225353466821872323373988774742886257634554492986263000991916162025729488498355652641795003761580459921554481489686256834851459875811740136904224406127489053616527179337702218188500141480499685963684441287454299416143478812210453604167106755186496933946941101995666499625337342874896290874598793762807901548950227554554414664609196943297686890608363389469614482756296883155386928202141110065296438289737306444856259578850253472844546966973468667101182605326128540969459377298760744299271468618177869739561034434868451673171639009062063553910237599955135353247149658350060719490938158663444273818511743676268335885984203590795531278434844085297476300100416037082148977825802897265144933557204201980370677172632210905897703318155746648262856870332427816845098164789498229719718534464911251375561189479719450012016535383598980485703646035506084225417512357801737155683230600348857851538535811912829357253184064302541295135773353835546554194396497889595594805060105102513631701023440449278751934741187796656465805317874990393357650321391877750871806439035954546882857309568761968070472605936000626081291053559762686911154901686447083301948763209399453698659965949207796954278719891564120358026457085016913193922298304469395198494479269777539845486648306800463722374028401296076154747542802645452777401720557801902012692162238225756460261469651951082142521761673077289133208007157399543475749282695906197172055102484299309749804083723881837891889770953024027885679066878828381358605782862406283541243079360124516509701136860532465330667191065999992866688901883812927163499036952085051674737243272779185299575705819702010788932474137187500169955481718207510237387496291839463474060805423334465661363558500379246142431923366891149914314228109271211462260711073695032722453866312028208539422688665316553382855751199056398201114905337341278736755764408786826222659886626018173949067718329164963370478958707848086963976141497023632965116934573486309682572919504927498496944737788832788742427494311924110917259439353641308705519431569542869282775351997025183071815315657965129899683905873255791209951813538520917074482518747854112580932071897380243739983979026566034924087906233407447086373968078154501948254514785885958418362378038345625832343876259146819411278168380672070442745046063394417405444438916304166801499998968971127183731021063362203334710344971452417) (instOfNatNat (nat_lit 303578866650184733544723753467630767535141562129690401420671408259060134924419490405024813674432909699302706324265428098400060334595450348030464743806928668266156885422683222704677022286612290070742688452983289947834929238223763617739062460945554581365959829206871537860178285738355753664511179375155971282241577726890710874990906527229434648445264166202792423619792488389075969077169071249171241912476784301143777097305310395516705333019482093010918616133180919752307339599143868021119381907288495159595403673908489917993887781161179494344468581939787402101393117494868782815816480761656452143441766685040957506627233863976981779095954541380165746902942732752060065888713940568634225289437407509112615872105042649361441981403102717589981096927408388550607143651982514069970544550830363094844139366272454200522247260045049908765295510353496327067432408367375398742878453470833543509344627644108528651214943389288814435721472552774610334285415768444452929736839003389253713124659926745151926708989352787476932307688805317508369250753983855788093867482934792294588041007277073547016263010521164922335419345769904587890520385347100698268812279815695519039303658110649228062739214884032094784880251672174321423076992086375247049586670960970529390696642358297903473109738068994443653419886976006103895883173302251576963163089023266813965627086649756544380331004207508811835741373671143178438279045819686577426484486572475911350163271690724756966687020662818107309324703541752815930630348467319046717765131723420581484113871528045225353466821872323373988774742886257634554492986263000991916162025729488498355652641795003761580459921554481489686256834851459875811740136904224406127489053616527179337702218188500141480499685963684441287454299416143478812210453604167106755186496933946941101995666499625337342874896290874598793762807901548950227554554414664609196943297686890608363389469614482756296883155386928202141110065296438289737306444856259578850253472844546966973468667101182605326128540969459377298760744299271468618177869739561034434868451673171639009062063553910237599955135353247149658350060719490938158663444273818511743676268335885984203590795531278434844085297476300100416037082148977825802897265144933557204201980370677172632210905897703318155746648262856870332427816845098164789498229719718534464911251375561189479719450012016535383598980485703646035506084225417512357801737155683230600348857851538535811912829357253184064302541295135773353835546554194396497889595594805060105102513631701023440449278751934741187796656465805317874990393357650321391877750871806439035954546882857309568761968070472605936000626081291053559762686911154901686447083301948763209399453698659965949207796954278719891564120358026457085016913193922298304469395198494479269777539845486648306800463722374028401296076154747542802645452777401720557801902012692162238225756460261469651951082142521761673077289133208007157399543475749282695906197172055102484299309749804083723881837891889770953024027885679066878828381358605782862406283541243079360124516509701136860532465330667191065999992866688901883812927163499036952085051674737243272779185299575705819702010788932474137187500169955481718207510237387496291839463474060805423334465661363558500379246142431923366891149914314228109271211462260711073695032722453866312028208539422688665316553382855751199056398201114905337341278736755764408786826222659886626018173949067718329164963370478958707848086963976141497023632965116934573486309682572919504927498496944737788832788742427494311924110917259439353641308705519431569542869282775351997025183071815315657965129899683905873255791209951813538520917074482518747854112580932071897380243739983979026566034924087906233407447086373968078154501948254514785885958418362378038345625832343876259146819411278168380672070442745046063394417405444438916304166801499998968971127183731021063362203334710344971452417)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece232_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece232_q852_oai
