-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece196_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:31:39.799209+00:00
-- url     : https://prove2.me/submissions/6a77f7c2-a4de-419d-a17a-95b7708bc163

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
private theorem piece196_q852_oai : Chunk 3826167876 3849300000 :=
  certify 0x300000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff3848a57c16ede50a0874d001421a7b0a25d496a4c92048209330118538099489340cb91c17a0ee023f32c29601fd61147b3d731bcf4069654e8997f364bdb5f9603560d51277410be48bd4b02069587ddb94129c68a92040023bffffeedc52b9ae2b5954d144b0365391b3117b802e807e580f7659533ef028a3732b13c09457fb068f3a8936be56681189c74ed0d650df480c90246faa5361ba19428a1920376840eedf52cef03d4cb011ae756ee37d42015be920380a61874770213b239cb002520652ab5a60439359204d7cd4b4c7898b390b91340800857ffff4036e08e8673839d796960336c54adb8a0b59d5b5f3406d550393dface3d2daa480f0db99c083b54a7ea14cd0094e2ee0630d37b848692046b1b9c3c3ece15121b24091e70c9657c49062b53a680844124982da823dc5cf2c03d33de13e39cb3dea08115e7551a4799ac0ccc0cd01e0301d4f94d68b69a181899f94a6bedd550df592c0823186e867a296c1fa9a681e84c7c5b16eff6d37a49021dd008b2344d642faa9200cb4b26de591ebfa0d124063b89a8186613cce7e01f136b2c22d09af963c4b01db5947e91d132a5560e9a0343aac561db43e3edc01340836996097ec275935e296050571f50420be7751cb2405f338b685f67e8a93ea96056813ec1655b7e25b5c700ffddc959118d0fc833a5812b0f62d18e00e47acf5cd03c5ddc84724186d686292036d117aa1c74872b68c701e2d7d0d4edb973455469a053ec13024568a722618cb01ea6f38515c9cda748469a02747dac8be1362b372d24098faf82456b08cbdc9496042afab1125a916b73a353400595d57309dd12d242a480f4fa618efeacc22e9d52c07480f707425e0f1d49396006cd3b935a2c43d6151406fd99b7b7f1e9641a22e6812c484438d263bd50d0c09a7ee66bba21652a2e99602a993a325c7999af4d1401737d7c12f7fa35cf18e036c01f5f86652ce196d2406ede1b528d0c81ca97666810df5c9c62c4908584c52c0800ac800058006d8001e800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3826167876) (instOfNatNat (nat_lit 3826167876))) (@OfNat.ofNat Nat (nat_lit 3849300000) (instOfNatNat (nat_lit 3849300000))) (@OfNat.ofNat Nat (nat_lit 19844610386850413103105623119241415184349859227968149489918910956907555395969437366489354525106028105292514519155343902556219949193267239642598130466202759717005496269625613844257726301818427964783934787877414695599251558013776962661792791870639432289868701824735028648210814798303065560499770325041561092874855196000592996332156397273719700293136994075312698213396423295584598874199883782904289689723043336314118857631881270722547108494391697649565602804874472364875119477102498395083998519965655712585086501909398591448796919738463244921567720081054800206692543566801058308079782137356835305923523345875072695440379543731000075977990230165267539263849713149569126558043577612840832862636060322354313948128796958866243711634471548356216292243829739909524579089184238472031252134715897333844253924017660866720961365547856075739299190154722949311862960072502785925706367743451589860522906782844054818110639176151371012896437418014155206353395822323355654481895526416454428687555224502457194485589343654600464778347075911294326855489491996762161496540941586608477747089930257107634795268780108867626397403427536676239369328579933706675723776258637507762115457663400647612556969298171970998354934873109149702550784532328836505558978077679560969026113897897427410640206484772085413840447769206384036473745828821098066927495760977746620598580466499095461005563627512365888608905189696273329656825841727103362751290161052261434333069278825640125199406924075344667365680033892094939662345139663100264782899285541330922453115314271935830231831064208431412650543496973700608146556198316414134518792384188699294474266625049845061944613716505474711105108386867947113570330841065183491742520284696123902669844228080255026830706985640316654160805714661592892866493979028379161808043825456023076487406104788790671422529904197192569280212886778962249574739247971790249390690926350840384249756420724173684847182162178248725494802650979617843559169301770837664928726716214838988456397257305126806589947127635434183602063895221564758583866161232270482251144394764594510331980050978340081900390208920326555127753988413772862184036448060445940884637456416248890436726044614411614772681290062175006823463710250283216440111657772987671812077923120116922666891675998877210561489560815413640960053511963801272494083311059496364166198235042008820933118355508876162879151619721825832088932547335859311009228848611410047618902149345115948047087257075613987977761232546473005933269403925240776852456365827002900813193130627080079917771756932474423789346018585679319314316007656778305715860493597453741717207352855215588114167407019967898563609906951616997874353448473771838060851351524069405501442939743957308364936981250048) (instOfNatNat (nat_lit 19844610386850413103105623119241415184349859227968149489918910956907555395969437366489354525106028105292514519155343902556219949193267239642598130466202759717005496269625613844257726301818427964783934787877414695599251558013776962661792791870639432289868701824735028648210814798303065560499770325041561092874855196000592996332156397273719700293136994075312698213396423295584598874199883782904289689723043336314118857631881270722547108494391697649565602804874472364875119477102498395083998519965655712585086501909398591448796919738463244921567720081054800206692543566801058308079782137356835305923523345875072695440379543731000075977990230165267539263849713149569126558043577612840832862636060322354313948128796958866243711634471548356216292243829739909524579089184238472031252134715897333844253924017660866720961365547856075739299190154722949311862960072502785925706367743451589860522906782844054818110639176151371012896437418014155206353395822323355654481895526416454428687555224502457194485589343654600464778347075911294326855489491996762161496540941586608477747089930257107634795268780108867626397403427536676239369328579933706675723776258637507762115457663400647612556969298171970998354934873109149702550784532328836505558978077679560969026113897897427410640206484772085413840447769206384036473745828821098066927495760977746620598580466499095461005563627512365888608905189696273329656825841727103362751290161052261434333069278825640125199406924075344667365680033892094939662345139663100264782899285541330922453115314271935830231831064208431412650543496973700608146556198316414134518792384188699294474266625049845061944613716505474711105108386867947113570330841065183491742520284696123902669844228080255026830706985640316654160805714661592892866493979028379161808043825456023076487406104788790671422529904197192569280212886778962249574739247971790249390690926350840384249756420724173684847182162178248725494802650979617843559169301770837664928726716214838988456397257305126806589947127635434183602063895221564758583866161232270482251144394764594510331980050978340081900390208920326555127753988413772862184036448060445940884637456416248890436726044614411614772681290062175006823463710250283216440111657772987671812077923120116922666891675998877210561489560815413640960053511963801272494083311059496364166198235042008820933118355508876162879151619721825832088932547335859311009228848611410047618902149345115948047087257075613987977761232546473005933269403925240776852456365827002900813193130627080079917771756932474423789346018585679319314316007656778305715860493597453741717207352855215588114167407019967898563609906951616997874353448473771838060851351524069405501442939743957308364936981250048)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece196_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece196_q852_oai
