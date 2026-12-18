-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece380_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:39.269944+00:00
-- url     : https://prove2.me/submissions/3dfb59c5-9c9d-446f-af45-b1a26392b21f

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
private theorem piece380_q852_oai : Chunk 15058343332 15060762052 :=
  certify 0x513bd0e9f17977a19e41c69806173c55de2e81b4fdfb3a9a36ce92b351f819ddfd7f1cf1e3100f9099164b5d340f585cfbaa01ebc84fd2635d1ee3d17570d1c5aa78f55b1ba6816d6178d3b3b0ccc02b4ea3d39eeea90e4cf423ac816d6178d3b3b0ccbef8f46eb9ca06ed974a2480013b5c5a3532f090fc03952042f129683fdf58e00e67fdb48d7d26c75ce93440c61c205806fa596dd77f6b6aa3ecd27cc56d2404a8448ec36c17b66ed68a880e73a9b62563d134e4da9bcdce4239bd6c9e38100c53c56b3340e5bd0200915675c6dca8fb38a032c9cf1ee85345ee4032bffcae09b8f9f407219e01df4c38784f7aed531832bc31c02848970a9a067ee412d7133b305c5140303367b859bd950d6bbe9e063ec7120161cb35d17de52c76968a0b1079606e3443298dc8fa24bf00e138de0aeea3d085bc06781df42e898359745b8f5168fc7867f130ed3264da20188c8121d9e6b35ce8b1a4d8a8f92f8fc24818b60367a636abe60fc03358bee5bdb323a4bf309e054f3972b0282ad310a0735dddd63a6f507172e1381db8844413ac8cd1c8d6c70fd2d1016e79e0785d9abf71eebd9109ab1f3250fcc388458737ea036620f472b1c0f29c5e8379d45b9d65b89dbcc36192e51c0c6fb34965a3de0763fc45a6b7d08959a930330be5303dbbad275b6ade77766a50fe7a681aa865dd0676930ff01e636eea6da35d8dd0ea3f60abd7f734adca64da53dc4879ac962f831a3c22a6077d5dff74318332dc3276342e9e6e1704c8a06bbabaa55c327a58f40d0153a1bb63c242760c97631cda0971826993392534d77ece6abd7747601cb09f5fd022ac08bd7e62b481250d7a06c0afdd6b7d07c8b59a3cff2f6dd08dd8c48399dae7488e0dc8339fbf83422f53d3034a570341507ed973befe4df9908e36206749011561a8b3359576720762979097794454c4454bcf166024f0ddf4a2f148c0c01f43163ad3a96646d0a34ca132cf13051c9037b7b86053dda1d0df81f53646964df49d2eae0234ee4e598098583173adebb0d67ec740c1a17f38063fd1d103d16f6d8d0b6d169e61fa00b996050e9c1df26256818b97c1255d8a0bb41e05b2a070b9be3a4c3035aae8a7c0335994000fbffffc00313ffffd2dfc4eb4590c3127cc1340215056b52094d1ecd6281fb6499cf305b0d20df1c04972ce6f3d37730d028e054c02dec1d88676f58c7034315eadaef1564e61e380762453597d223be814503445ddbec9270e1d6c8a034d11ffa3699cb41cc3030525d61b6a5b1fdc61815ba87dcff1c44bc8410379c6f20bc07fd29dce3803de57179dc43db2ec0c2c42841f2172c947e0448f181f3e3222d40ee24c4eea71fef2243ca680a2069e33faf84329b2e18d5901c842dc6e311e99b7b970fc94cb5a753f05cc90098255dcd587b4f37a044b0c49fe5ba5e43b011f5d7b99df3288ff64c8a207e262bed1ac42ee7378960f0448175f8be72781aa24097062c52796e4503a8c6d8d9ae5f7392d8c9b743556317a72a0ed856ca11a81252964611dff3238188147b5f025a30d8706023fd1a5dff1df8189169ea4b72bed0bd03fd695e02da5625eb6a381a5555aa0b4d822222e0fd4e008a90956a25352a51d3528e2132105789eee14f0151030b69f7591c30997057eee9cb701c5cc9fac903cd50fbdefbff2fd37467a356db894f3d86258385001a8eb9f24af2746133a7bc9a20128e7a723bf38ad3980063800027fffc7fff8800017ffff8000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15058343332) (instOfNatNat (nat_lit 15058343332))) (@OfNat.ofNat Nat (nat_lit 15060762052) (instOfNatNat (nat_lit 15060762052))) (@OfNat.ofNat Nat (nat_lit 6960693379252588988500711270764799758781836244717885782850576239887813548559706039272664235763614292984081148842177890060675312510235603634171711758435258777958849136153908786696896751294269602580860675678783779415194322852166091396318805267513221910809421635553656639080928580475811658883110518388942187288893113062515372335042168112936608592879864241784834977548695748199376538510967855191745344222398553317578470838284774260536366731736967202049119067357791710939322153796433714050890539196316032923389201207287096170561835306903549356947000518669441221621732945096520119445521677093467411207972008401854442930834228992321393416693863497640321401423145957150778483729872131972524004685603588780363723393272167550864327298356942546395031991190083161797530983105906117648910003093189305105610513002236416357305668555084034025788472010076880397336756264393361479288017687546400797937209793637944399077957000144602669891297996583716913162092736490348865543046689289588323163372042353043454045612810288170256906801069057511908035490822801110014107461138239986031165133674785345484030847051077923564471479797618454767719570755570977946628716866483308695114813908927921463970074784604698800655801884077626697577993767004449215303373853636420660828818045010189394667331067978885292312124248745146405690100260396311009013553411840705938727226973575437449596041356358638036369649455425037675518728053839676777917865011657422834405848608103775192881824702804339765960869530310269998673582684045895987636210004332278567030899338636151758103433090561003937561453683599613909188906541251724838844005770566169941538303657364050399453721603439616820085669334637311576412933615161531907333926908736237747812528805818714165216882200522490366930106037381366962031046298543542396710865955932558082391383738258751257497527926346507579082961890767443222560987719557986466900935514693312394202684657106978213628833051324198103659657582456201906442752602478309975515644698058667917985899121753812958563818852562493948760586969367087795149927887138734465037856594092986273350047605476033234095772879983022452298447471214637340473323943362945443537204563687431598578807951653532508241203315456753634725224450011357263035532046623569534869512445291815571498459963326040979979714089391849928235550885949429332536585230958011445711512470218834565718053294685984760721789974864401373048705616417787454638827325145978884559545737280083466954303162543361469306325194746481737803962436059713225429482080379892139748152336401954851322744388816643369733799635723645830879639903037990895141811356405464171101325268500639535225628580036015770038589194918886811686653953459065757915215439026431307541742398957679737995333162083521622054213717644215293916424137127565963852570022420446584304706624951381229704689149204106214163713520898888916254917394848784788506814138018279903788533257114223945240930192511342602287668431245630404571246913954036513550471968110901708957016380317335272740936466159698739900434631387839030123657208774758615797775650380054531) (instOfNatNat (nat_lit 6960693379252588988500711270764799758781836244717885782850576239887813548559706039272664235763614292984081148842177890060675312510235603634171711758435258777958849136153908786696896751294269602580860675678783779415194322852166091396318805267513221910809421635553656639080928580475811658883110518388942187288893113062515372335042168112936608592879864241784834977548695748199376538510967855191745344222398553317578470838284774260536366731736967202049119067357791710939322153796433714050890539196316032923389201207287096170561835306903549356947000518669441221621732945096520119445521677093467411207972008401854442930834228992321393416693863497640321401423145957150778483729872131972524004685603588780363723393272167550864327298356942546395031991190083161797530983105906117648910003093189305105610513002236416357305668555084034025788472010076880397336756264393361479288017687546400797937209793637944399077957000144602669891297996583716913162092736490348865543046689289588323163372042353043454045612810288170256906801069057511908035490822801110014107461138239986031165133674785345484030847051077923564471479797618454767719570755570977946628716866483308695114813908927921463970074784604698800655801884077626697577993767004449215303373853636420660828818045010189394667331067978885292312124248745146405690100260396311009013553411840705938727226973575437449596041356358638036369649455425037675518728053839676777917865011657422834405848608103775192881824702804339765960869530310269998673582684045895987636210004332278567030899338636151758103433090561003937561453683599613909188906541251724838844005770566169941538303657364050399453721603439616820085669334637311576412933615161531907333926908736237747812528805818714165216882200522490366930106037381366962031046298543542396710865955932558082391383738258751257497527926346507579082961890767443222560987719557986466900935514693312394202684657106978213628833051324198103659657582456201906442752602478309975515644698058667917985899121753812958563818852562493948760586969367087795149927887138734465037856594092986273350047605476033234095772879983022452298447471214637340473323943362945443537204563687431598578807951653532508241203315456753634725224450011357263035532046623569534869512445291815571498459963326040979979714089391849928235550885949429332536585230958011445711512470218834565718053294685984760721789974864401373048705616417787454638827325145978884559545737280083466954303162543361469306325194746481737803962436059713225429482080379892139748152336401954851322744388816643369733799635723645830879639903037990895141811356405464171101325268500639535225628580036015770038589194918886811686653953459065757915215439026431307541742398957679737995333162083521622054213717644215293916424137127565963852570022420446584304706624951381229704689149204106214163713520898888916254917394848784788506814138018279903788533257114223945240930192511342602287668431245630404571246913954036513550471968110901708957016380317335272740936466159698739900434631387839030123657208774758615797775650380054531)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece380_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece380_q852_oai
