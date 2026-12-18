-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece650_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:49.106216+00:00
-- url     : https://prove2.me/submissions/4045d20c-101d-4d55-b83b-d1cd2e410ecb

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
private theorem piece650_q852_oai : Chunk 34892628584 34973331201 :=
  certify 0x8b3c1c8137b682d0f40326ff766d234f4bd508e00ed943ff6767af3bd040d06067a4d780197a6143114700faccc923f187c91e39a580b8c4e24cd5923ecfe31c06eb6a2108c576980daa4818834d5c4f170a6660d490338b3ecb08bd450d5659206ef613ad78cda623e8c700ec32475cc9ee095cde3807614e3e43b4b194af4d2c037e95dea2a45b3f4ba28100022fffc1a89c1d051e1c5afa41035a37cb501a01a7a9b8a06161eb8e6e872c935584b005e48e67b12e50ceaafe58182136fb10fbe64a5231c0912fb48caec3627088248100032fffd9e077a1022a8895048752c0d578941fc817febc97a4813804afc19b921569871c0c63096013c34df829a28188dec2efa3af60e34ec9028b89ec86c8f4890aa8a07458078dd23f0a5cf044b0200065fffcbfb1b522cb16e546817920390651360e89da3ca05240fb83a3e4faeb2be996281d66ce5eeffb65cdae450200069fffdb3baa402667d5718afe38094b7a9bb376f9e05f91c0de61fe894dce51eb586063c217c3d8293f538fb2401d1566b865edbce27a2801b23b7de172493a67fc9020006dfffea00071ffffbcc6e339bc2196d2ab19204000ec0000eef8a802d25344c1971408001f8000580020800087fff87ffee8003e8003d8003c8003b8003980038800378003680035800348003280031800308002f8002e8002d8002b8002a9c5d3e1bf1015b0808604001b400141bb29e65f61e3f88b61f3403d5e483c4a66f26b23e480624cffd47a9eb7f23a12c0ee0275551215fb862e2810a985ddaacc61fc652c90297ae0640762e82d62e381a985fe12a0a1c819271c0f61002e15087eeb9eb8e009ec61be3c532085ad7240287e1037c553d675e81000790004c6b65fc6f19ebabe73852c0d6bc4fae285e825ac9a480543ee2bd00a99fee9dc9008fd1c96547ebe9e35a3806f9ee277f172d1f27d1c08003f80023324be670da3f77302c12680781a98074af16a7b4172c03e5eda283e29a1aa603960171c147d9ac345922c34b004619fe053e091598ab9207600eb5fd7cbc68870405e95f57ad649dc0df8b960117db5e31c9589cee0c701b3c49eb4c020d192d8a01c8c8d41b90a9f5882c70052e545be66d84772019eaf008608dfe17ac300da600839c48d5b03e63801e26b925e6cdf3e4b0c016b427b0042f48c058607760071b08fd331d9dc700e2545eea5a05671f61810008300043c717431123a462ceff1c03e79426ac05bf2aa7c9e6806b63da6450188d09e4c900e1545ac4689d666a82381cf912e54201e5e9e3c500bd96792e60049f1f820400214000f8b7f501b2c0ecf19b5b240e5a5c6eff5182ec358600fde6bfee80766a60ac7016d1dc05324587392763800cd4a10e1710f533d03ed80ff9466bee72df806b019726bd903899e91c0316321a10416d6fb7e001eb57928814a86dbf0306909c9c416f6365f8138f7eb9e1c2051aec03f7d72ffa672e940162810409bf6f212c9b8bd0221e6fca785d81f77a0400214000e45b812bf1cb878990114033964f754f4eccd1b18e0398c41cc442caa440ec700d156cd1f51db6bbcd8a012321457e7f26c83b04080041800328001f8000e80009800068000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 34892628584) (instOfNatNat (nat_lit 34892628584))) (@OfNat.ofNat Nat (nat_lit 34973331201) (instOfNatNat (nat_lit 34973331201))) (@OfNat.ofNat Nat (nat_lit 458044593711744990124950525565254174634632611963786216902582410142732212876393154804833411421155560643090585028819810296918051064544620610126415775450869723525795117514875390057260451876957329667192939414717936555240397329450861783343834566449014992049670140628515254377276349135399833891341539294872327419416926829805788673619541738119576276451384888855590642337008346643261040976252017575358967011090285213933270909775690958365152130059015457319435613927969635874528625320070619636563831159879030030137254499133223461944849221700350429500259204666629776947793627620415679441672206325502337195961546075376916899990058109545288339878228610366016985957317554093697689752556625825226378002440098669987164983320476037645605537568113492408210833871707529484030762014326686417606034456545156064061513835448404539144550840865463670631952607817303730144961848004161053954190067048476073606060481757446974423487868818153743131013811819395682529301422068503449970434120562345304591501083622649079167841453670229661870340297160099939111747006965805639507470995195336299709851866921460669800174132865966866185750058535116921414667583605268772415368225870622556857155673583711237305273887106005440588930839600650075997584485115699226649541536854348717680904094945409463917536474494176693713184630579053541824906280937888067848942357731435108176246144844911240000957182447610721067203476573045058319394222555963630280938348568629637069417556375771297857882466879315579884507026691351998222778317863521921623669171839449659382613375656746055854453271357517513504555370671658774948673426806706644131148661619105132663380918382259294360666340171314736819002693677961017918138085329871179455010086778038200062747188024412759239594831337070575789069152324227374743778960113847119622996811844418620396286053664426767649566238300864405761532940238726002644478473351423116993771074221018105204324453052832188919442187520369984087871001677743275796077179758173958294307427304430945131179125787925641124061979330378605347351333976223288229190904392046496640541742427776240128446005771383562446748500590343350013956165829983459703872566899838905895178107321849162706867558524773650342859176885447369818079571500505145285429084220469302339490492441811007483831141587410206927809130644638139102210861312765399268406208294996053347516313841581486319898871358619225221790553638917265060702469206441831415072434664354552440029223525521558856862915369053749739001192893629543904778813081475864939245976256893768346963703079954760400175803906126227005485537938654727008244470460797051513408987594329209039870373608710108994258661220225399187149793817086090081526476169639177510283724847101168256644614728255150251562053109279825836406507304310962323733501545559529847221487227175148939537575679692140843170403975176) (instOfNatNat (nat_lit 458044593711744990124950525565254174634632611963786216902582410142732212876393154804833411421155560643090585028819810296918051064544620610126415775450869723525795117514875390057260451876957329667192939414717936555240397329450861783343834566449014992049670140628515254377276349135399833891341539294872327419416926829805788673619541738119576276451384888855590642337008346643261040976252017575358967011090285213933270909775690958365152130059015457319435613927969635874528625320070619636563831159879030030137254499133223461944849221700350429500259204666629776947793627620415679441672206325502337195961546075376916899990058109545288339878228610366016985957317554093697689752556625825226378002440098669987164983320476037645605537568113492408210833871707529484030762014326686417606034456545156064061513835448404539144550840865463670631952607817303730144961848004161053954190067048476073606060481757446974423487868818153743131013811819395682529301422068503449970434120562345304591501083622649079167841453670229661870340297160099939111747006965805639507470995195336299709851866921460669800174132865966866185750058535116921414667583605268772415368225870622556857155673583711237305273887106005440588930839600650075997584485115699226649541536854348717680904094945409463917536474494176693713184630579053541824906280937888067848942357731435108176246144844911240000957182447610721067203476573045058319394222555963630280938348568629637069417556375771297857882466879315579884507026691351998222778317863521921623669171839449659382613375656746055854453271357517513504555370671658774948673426806706644131148661619105132663380918382259294360666340171314736819002693677961017918138085329871179455010086778038200062747188024412759239594831337070575789069152324227374743778960113847119622996811844418620396286053664426767649566238300864405761532940238726002644478473351423116993771074221018105204324453052832188919442187520369984087871001677743275796077179758173958294307427304430945131179125787925641124061979330378605347351333976223288229190904392046496640541742427776240128446005771383562446748500590343350013956165829983459703872566899838905895178107321849162706867558524773650342859176885447369818079571500505145285429084220469302339490492441811007483831141587410206927809130644638139102210861312765399268406208294996053347516313841581486319898871358619225221790553638917265060702469206441831415072434664354552440029223525521558856862915369053749739001192893629543904778813081475864939245976256893768346963703079954760400175803906126227005485537938654727008244470460797051513408987594329209039870373608710108994258661220225399187149793817086090081526476169639177510283724847101168256644614728255150251562053109279825836406507304310962323733501545559529847221487227175148939537575679692140843170403975176)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece650_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece650_q852_oai
