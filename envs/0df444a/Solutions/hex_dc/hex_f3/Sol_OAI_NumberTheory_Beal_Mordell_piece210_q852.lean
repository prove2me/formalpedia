-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece210_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:31:56.957541+00:00
-- url     : https://prove2.me/submissions/252cf134-86eb-4959-829f-60f4f0f5e0e0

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
private theorem piece210_q852_oai : Chunk 7548131248 7549243564 :=
  certify 0x6f51cf53ba3f7045e21818d79ed4728c85104a932c099e0d216036eb7d9ae8a68041cce144d28afa02604903cb54ebe46b8731e0bc9204004b400359e6ecefeb04393cb2c0cb0266ede6a8561f62baf0b6780b09b56019e029c82aa4902991cc358ac1d671efa79a03fdf9f6895a49f3e9ebcb0010ee880e4419afe72a381989ce684b6b763758dc902443f53033c993bdbe638155552e123b2ded85924902943565f236183afbc792067b405ad5804620ef40b0d9ece1bd82bd2ae38e04d0e367771503ca5ec302a16d6b41e05ff0af28a057883d0def6241815040bf2eb70ecc7ad70820815812e362df18971bd01aef8ba4e72e759f3c6c81eb81a30c8cf7f42fe2eebfdbcc26efdcc3b9d1e8171c59cbf1748cb5cfc0a92de14c9ea572eff1b19e04ecb459778f2f969d040e8bfcff6e8d6f5bb7e05ff2e36c59bf71877c3009adcae21087140ca61812a73d46fa7d1f3dc4103622ef947c5dc50476181b588bab13576e9f3ec5025621a5cef063ee9f579206f963c2d0f5628640f140a45008efea482544f1d96011d680e2c2540848eec7027d41b63bea01e7c1e56580cf6559c73e2bdb4b63c9029c7eb4cc1b8662427ba5806cdba5f32378e0dde3c9027ee6d6f65c1733817d65813ca1e55966170e52b144d03392c72a868528f9737e5816a72ae6a27673cc97532c064d787429b22080e79b960366eef975fbf0bfd6b3cb01611e19352bb12ba4b4e5813ddd20bb0edeb0bcfc44d00f6384a2da3bd17257965810025d00103b57aa40ed943034bb432c0a85b5606d35e0618117a680d0512456ed85e2e4adf2c0b69be5f17e5261c26da96055eb179196c914d7366b340b37917f9e70e0c8127696077c09e0a6cb6aa90ccf240a5fc59718c5794aff72481a5604be3ab4d0974410258a28e09b9d9180af22580af96a53bfc59e673a51c0a16a457e1f44507c9f69605bb067dbaf3f3881699240ac121ff3e2f16f26eb19606d809e689d74f589b147027a2b62d396caf3a10b9204a6f35ea43122d31eb72408cf08f691d50e637a124812e17aad51bf397f0a949023685785ab7fa84399a92052030b6187099b152f1240b5eb0a3979342e99528e04e0260ec7d1714952647025b5478543dff236abe3814ac0685858c1869f594902d61481e1d55054b5a8a0245b90ddf4287c53c4300f01342d5f4de530382068d2816d3486e080243030e27f7642322d9b813be6f812ec486a2324503cba473d728ee8221f80e8bf253bddb9b25d4102c522a60dfc280c99218177d2ce43e8e970e741008eb927e81f4a5d47a054d718096fce25dc1040b6f446bcd65634d97e03cd378bebc2377a45547031fa3a144d1901e70c9920572a4755de5f28b7029fb3ec41f285e4fe749205f24e89edf7a2e14633240a0381bf24d0966605394092dbebb3b33f9d240a9c97773435f729d1825ab2aeb2994934bb4359d85724765ae623a6048cc7d38b40d010aa819001d82e859825cebf9843f4dbc285b2b7607feee5ab173083923914064f806bff3c27b76822811e8d114ee1b7dfeec080138800ea7ffe47ffe0800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7548131248) (instOfNatNat (nat_lit 7548131248))) (@OfNat.ofNat Nat (nat_lit 7549243564) (instOfNatNat (nat_lit 7549243564))) (@OfNat.ofNat Nat (nat_lit 227893701172621877403584899200800786224051794185239294680562817547632015379616166050522605721660479197457365783854147705375511146976389379444349065896791803117345628067818188200383963833618452539604196035029023405869575526011000123409034803278880064790595386835401216016772594419684028230226894854846731020120332995506334527139700566872627611545680342048571884123333911091030675652529153262771752165944095699820008881085292323439185822281086446981565343326043182992927820718226583324999535503355143757628564992639471798776523531187125191217250362142690222994947471197304468301962851143308278519673357563818860161692576421583250751804050792624924814932609475683653893883069565604618783121863991445988480755886304981050307101465673905407431845546696781994408931345705284608171903666134754893691582628269259716979261590578604110432111572746413315059463919300829911887767982282649297913632019307862201437482437523440284973524625124672358381217517504340490947331705566109980818341503813709466256708910557321058714749155413658456255559761959098757120973344325214875149953994470764173678552789239931098058992658588679583465602207716542755678299119421895171300394053299038944631444790398148054253217507367414094536714526802925557363051099391740358284693795735042149101510150162461190894518648591017976994760408227268027796683734555450591975402869592920123670642943325230955425889349517738038968293883839379042548101596581525920763826438227681710323268000956650645144311334987404007791589303853375794534434463380547706130595882368205324681226805551798982256598793036665159778139369807450892058780619958904735250272314921214928487965371782570634006394487610584626385851037227164485481345162548868663280539749609120004499985256676884219588343841264592286071762342186143746504448138240930323896246194775798994958635527830796258161754954299001676746603866411712561708778007157271427853717989890578220950673280877528177431170221568234642296518616989107180582784467251011746853774009112106565181334415416411011568150061195740530699796512373651597632351986862670782282255106153151345068171025654084609815128371396555669988883836596680325340142700506248912333618004960954506611410854216202524419767283060100692590584738771158129724299269069038557365644996542891860789349665412515232639305318824591230772102330999622004844089815531731331556118205281908537829502593752268812783718520751185883551643500082686766446135896555093683085058658227837263891404519338704401874610359092141232166264555435507911969057996415042403083430554982546502529841118100247457522872898907994524223576396785214194604921347869078061613753026089048961858463730947339518855288443283249274195990496301928836909386042111062053936690177495647499692292499435316589027131393) (instOfNatNat (nat_lit 227893701172621877403584899200800786224051794185239294680562817547632015379616166050522605721660479197457365783854147705375511146976389379444349065896791803117345628067818188200383963833618452539604196035029023405869575526011000123409034803278880064790595386835401216016772594419684028230226894854846731020120332995506334527139700566872627611545680342048571884123333911091030675652529153262771752165944095699820008881085292323439185822281086446981565343326043182992927820718226583324999535503355143757628564992639471798776523531187125191217250362142690222994947471197304468301962851143308278519673357563818860161692576421583250751804050792624924814932609475683653893883069565604618783121863991445988480755886304981050307101465673905407431845546696781994408931345705284608171903666134754893691582628269259716979261590578604110432111572746413315059463919300829911887767982282649297913632019307862201437482437523440284973524625124672358381217517504340490947331705566109980818341503813709466256708910557321058714749155413658456255559761959098757120973344325214875149953994470764173678552789239931098058992658588679583465602207716542755678299119421895171300394053299038944631444790398148054253217507367414094536714526802925557363051099391740358284693795735042149101510150162461190894518648591017976994760408227268027796683734555450591975402869592920123670642943325230955425889349517738038968293883839379042548101596581525920763826438227681710323268000956650645144311334987404007791589303853375794534434463380547706130595882368205324681226805551798982256598793036665159778139369807450892058780619958904735250272314921214928487965371782570634006394487610584626385851037227164485481345162548868663280539749609120004499985256676884219588343841264592286071762342186143746504448138240930323896246194775798994958635527830796258161754954299001676746603866411712561708778007157271427853717989890578220950673280877528177431170221568234642296518616989107180582784467251011746853774009112106565181334415416411011568150061195740530699796512373651597632351986862670782282255106153151345068171025654084609815128371396555669988883836596680325340142700506248912333618004960954506611410854216202524419767283060100692590584738771158129724299269069038557365644996542891860789349665412515232639305318824591230772102330999622004844089815531731331556118205281908537829502593752268812783718520751185883551643500082686766446135896555093683085058658227837263891404519338704401874610359092141232166264555435507911969057996415042403083430554982546502529841118100247457522872898907994524223576396785214194604921347869078061613753026089048961858463730947339518855288443283249274195990496301928836909386042111062053936690177495647499692292499435316589027131393)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece210_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece210_q852_oai
