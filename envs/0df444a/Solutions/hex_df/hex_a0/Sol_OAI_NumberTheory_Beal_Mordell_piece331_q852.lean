-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece331_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:36:46.755388+00:00
-- url     : https://prove2.me/submissions/c852eae4-7005-4736-a5b7-5b86b1bc60b4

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
private theorem piece331_q852_oai : Chunk 11450193960 11452135268 :=
  certify 0x6f802a89e30785443039204cad49d14d2a1a3687c700ded4730fa339dec86181adf30c205332e3fa6c503444f2f76d77eaed7f8a0741c58afcba08676f40ab403bb624aac0f878606fd754886a3c12339af240a643f77fac61da887e05fe71145ce387d5cbf03a570bfd9a5c3e98558a05e9d39de6da55e2e40d978cdd37fda8b20d8606f3e0d3b0f0a409b41ad56f9c539ea16281a31c8b50bd553b5008843748675605af3ab9206b5606b3f9967329d040bf2055089b9ed104afde9f3e2adb8aaa39621e5edd7a985fde38c3f2e804218c2a204aca9edc404016d3b614612c96ecb45aff8606bd3ce8cd91f1a0e034f2cd786baef392b62a3b4571a8a7480c213cdc48465f5d302b47fcae5bef3c5b7d091c224e1c406b43d0367e601187c6bfd9d81fb66b2eb76929f6d931c0d47b93f91b4b8bd9ed8e036bfc9da0097ae2e40d21d70e6a732a6d5e811a8a6dc58848755d4100a5c3860e94233948aee5819d50ed2d7f9c76dc0ec0db550ad2b8bdc809d034c7d6a79bb5003b0ec72cea004b498204cfb2156fc9bc787ac3018996146f25d2d295f805e97f2042a4be34bf0c0036545d01673a98ce0810cddb93c6ba46bee245030180dd0b518dfcbea346f0c062f23aace913d62c18601fb1e5dced19a1712c303783ac829d46ffc7c61805bb61654cb8b3b1ef0c08006c7ffef43fdcb4675a2440ca064808741eeed2b88d63ab3c9033d9518b29eac9c1236a581849fd474f1767dc205c901b98a3aa7cc619346e1818b83fbb0708e79aab450308131d3943d85c9d18a0502d68b899be288069140ebe14307491dc96ae476681a990b6f54e7e1d83d030a4bf2d6f7a0c11ec8a028b2ee995b7c8bd77de37440b2a1d12e8bb61b875fdb3e1cdbbccd8ee677d24879769b2157428b7abd8e252015294b2a8fcd5ceb820c007d3003ae0004f1f36369f98e9626b9af85feb9e04b03dad230d7aec5603df81a2a8ee7e835271aec1026c36410dc057d7bc6181f3380335607255b7c103282de0e3076481d7f8a0745385241f31ff983c303a1eed3aeb31711a9e8a07e10b17ff419ee2ce114000af66e4ef892747f8601b8523fcbdb82fd50d14098d83c6a7ab3c95ec860400443fff762e2077cd1db4df14f140bfec883aa35770db6279605795c5e283172d8d2c7cb0292fae73a364440c3663816ad00fc875f19fcf1c502e142213238973804f292079bbd0a5d1c50cdc704031a9dce2ee230860a628184ac453a6c31b8b902aa043baef6fede2668a03720a79ef4a6904fb040d19e2de373b185a802dd6ad7a39e6be96fc0df119609a1b9e43b7e05be2243bb406bd2859c703dae202ff0cfc89b81cc034abd913e92cbd03323ff92f0797033afc9da3772a0c3ee3b2865de957abb19c96bdd514608bac33925eb818042b375f8c85b4f79690f624bb8422c5a792040a2bd2e6ccb7fb7012cf8909b746a8d86159201c93b3afb690fc217f2cb03198ab706717a6afc82059d15aa8e22cb632b04083089447c2a3bc9d608069589af9c51ad3aec04ea00b30a59666ad7e042dd97f07b9df27db040d7152d82613b6849386074e426c9fa93a79d531408008c8001b7fff17ffed80002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11450193960) (instOfNatNat (nat_lit 11450193960))) (@OfNat.ofNat Nat (nat_lit 11452135268) (instOfNatNat (nat_lit 11452135268))) (@OfNat.ofNat Nat (nat_lit 6153996242029291017295208874158125422284023668628239435160840457079535047698197992557155451000431300849825219493171957819536184382606809178725861714623243303900598528565699361520703089969996504458148364902008832423643198534444871562106771828015731869897394573200005641592936675426046873079489039448593684726310606909108270845476037027472073305351126649507066537005659603440669607107343544572044671633498006558619028913847871601568018062063124444510549170873209342547049023223648946326653994674218335364930284536247653248970306842424144654294412483587164170037739890289914413367248901244910489552254703256060455358847996672574272497939428089880369685848386715851842038257732977782288940168589690901139066840298560591516932475961635283289657643096867936781415313524393710224689603055196719026128300936090456514031280110211126704971614324091647451632328399819582657523250796637113686924187965317377418873746480189961350709456437663453577080729340114866987754742666187874929214838743542308078043106479883930646164818941992381641448315836217232352931678760968765657462241489443740241316525643427968906911537176938264477911018357891497017200181077381148202019027228420314973649046670305274414037388892334870471424532072151950294274292582223440289220320113389742291667844929771719550160515319464691495619709202718988543647746055294868966619795891690237502635010299087152348674207529303724424515960795214606636778604717550272630906605680366654853423652495813243938359089281069099791032036756866882843557746041492669416739280869143529080573573731360582448809325866769132663464113872574381443946920528511488606090073804950691556913901978204676027051728132499491080095066941025489908975174703642886852721472965205312198738422440586918914813761694321093299516864194797643359581620954929863051255620608530651494494405308433937261426868657917758717164831976916035515868585782957867480597627431108750164625856822606973630963659123121082784746217670105561982646252275082971941110693086661318545780792843123368126640033686084134864051787509076085267152128694779303870356300304319486124229948343136286997670684875090848602443506521837183567805780737466198897077399235760430410364797032166880174030108638047277227192820352659825150317675114063557373101464002829201261174999006994636911445006340912813192391455809996616749320001927118689640935222362428555568430157257876894924421321915409030700588746662964235957094250409796371584899463159462793703831975291152650584550885974807645196598252232026384917944533823850873494134092715177539153210127065239009778261285716900032562935967383396171422626786813007786862771617194931487761754642998477847577058494678801712764187693181340843467098591032388204833381049316959129370498804869842415925302785869447569523723132961267089732449228143468118865340032329620587544578) (instOfNatNat (nat_lit 6153996242029291017295208874158125422284023668628239435160840457079535047698197992557155451000431300849825219493171957819536184382606809178725861714623243303900598528565699361520703089969996504458148364902008832423643198534444871562106771828015731869897394573200005641592936675426046873079489039448593684726310606909108270845476037027472073305351126649507066537005659603440669607107343544572044671633498006558619028913847871601568018062063124444510549170873209342547049023223648946326653994674218335364930284536247653248970306842424144654294412483587164170037739890289914413367248901244910489552254703256060455358847996672574272497939428089880369685848386715851842038257732977782288940168589690901139066840298560591516932475961635283289657643096867936781415313524393710224689603055196719026128300936090456514031280110211126704971614324091647451632328399819582657523250796637113686924187965317377418873746480189961350709456437663453577080729340114866987754742666187874929214838743542308078043106479883930646164818941992381641448315836217232352931678760968765657462241489443740241316525643427968906911537176938264477911018357891497017200181077381148202019027228420314973649046670305274414037388892334870471424532072151950294274292582223440289220320113389742291667844929771719550160515319464691495619709202718988543647746055294868966619795891690237502635010299087152348674207529303724424515960795214606636778604717550272630906605680366654853423652495813243938359089281069099791032036756866882843557746041492669416739280869143529080573573731360582448809325866769132663464113872574381443946920528511488606090073804950691556913901978204676027051728132499491080095066941025489908975174703642886852721472965205312198738422440586918914813761694321093299516864194797643359581620954929863051255620608530651494494405308433937261426868657917758717164831976916035515868585782957867480597627431108750164625856822606973630963659123121082784746217670105561982646252275082971941110693086661318545780792843123368126640033686084134864051787509076085267152128694779303870356300304319486124229948343136286997670684875090848602443506521837183567805780737466198897077399235760430410364797032166880174030108638047277227192820352659825150317675114063557373101464002829201261174999006994636911445006340912813192391455809996616749320001927118689640935222362428555568430157257876894924421321915409030700588746662964235957094250409796371584899463159462793703831975291152650584550885974807645196598252232026384917944533823850873494134092715177539153210127065239009778261285716900032562935967383396171422626786813007786862771617194931487761754642998477847577058494678801712764187693181340843467098591032388204833381049316959129370498804869842415925302785869447569523723132961267089732449228143468118865340032329620587544578)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece331_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece331_q852_oai
