-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece155_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:50.497125+00:00
-- url     : https://prove2.me/submissions/9eb104d7-5d97-4e0f-9c3e-277b362f78c2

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
private theorem piece155_q852_oai : Chunk 3814647880 3814711820 :=
  certify 0x307e22d63f0950e9d151c0766a1cf2d867bd63118e03d40de8e1ed1070295140422c629b6bfc0e9bd86062d8658eee1d09d094301aa687fba9fac2aa16181f0d09205da865b954101b6f9792b1546abae8203822487ee89a71a4d0406e722e55c6647e7ba0818dd2e591013ac736fc02eae004e1f56160f3229602ddb1e795bcaf33028e2c26e27ca9fde503a5811e4c1ef7a63414e74101af0fb2699ca20fa4bb9204f031e7cd6b0854e3f0238de0f62ccaea354a469a02b8b298fb2db3ed4f403c0ea7396cf9ac5876648079423484b3a4cf33d00d98b0e5b98e35daa82076233a23c69aad53b03827781d1193bc0e32181e85bfc96ed865f2ec0e6a964c5eb6af4c488603ac909a9beb029ebb00484c57b38b88acd5a180d08b98a82729235296f53c07d1c6dbd34d79e6df456f5bb5cc61a01abd4701a45c9fd098b1c04246f470b2046ecd21f0923b3ebafa1d4caa5b04f065ee82033094eb75bd9f0ae74873d54060daa2b80804026dfa906d1fbc79f91a05dfcb028222e4c990dea3b4a180cf1146ba01651d8723ab3d502910d84e533b795b7d4fcdbc113e859acc3134d0295d8cd2f5a24acf9f80ce2870bfb9cac356e169d4c07d71303a41da29a75a320c6f56fa9e662345022ecf755c7dfebba7a02ac3f8951e7e31ed4a35d440cc074be32419265c54c4e09f7c0a979881c702a1da789c2fe54567a0338654a9c24826aa2997cf01de94a98c2fbed96d01e1e0dd30e4da18a51c0174a1c5e0c73afe76030e3f2ab7826b1cc08b7565640951aa9aee066bf675ead90540197a4d57ff154b01d7057deb68e59b6b6f437646d0444ddf7240f88f7d84f4b4d1dde80b3cb12d389f59a0b4c6d05503992e452808bffdb74a95867fb77cf354f2f9cd017b602e7b40a59939fc84c82bf857393674b026711e7fc6aa46a5ada380a45836f233ffc2b1fe21555c097de44cd87fe109e7dfa97374ed01fa09d8854d340c6539faea378f9a6ea69b875b4fbe7cd8c4d2c0b67d9351829965f9e7b6a6b32d535d5dbd73c0f1312d186ae6f3a3638e04f20cd60adbc9b1f304067d57c05bc583e84e5c58bae06c6b99ba8f4a8eb6e96842d9a70cf0fd2f4365815a3c92855453b0d19e81117030a1592c9a9205f42371bae4a2bcb10eeca179cc173caaa681d0b174205d630fc9f4501365fdcda9bd2e99d81493634d4e038189592535d59944a4dac41de5b9e689d954a688dd13e6f9e394100455500299209c760e59dd259b10e2c703be89057d5398ff173d5d7d490c61c350acb72e74bdd78eedfe235102742b6e3e692976b51449b7d8fca703341dec4956cdb35b615d0a97e437bfa40a1745040e33a8c82f7945b685371f5dc4b48dd50e79a4a75b81b81271512d7947546ff33293d040ba69f0bb24539bd9382e93eb7b06d10cb03b87e4ea602f08d7d8206c410884ef35651af40a464f44e7b5a2f1f81c4143b788010d5d210f1734104b5fb1751769997fb60505e0fa74b2023dd3ff939d0cc3cb0ffd3b0d7862d38362cc86dd78acbc8b079f6665aac0cbb60bd598a322b9e05f0285c29438aecaf0040249e67569f361f81b9257327ea62c7e26547e182b0f126a0ce281aef532ca829aa800fe800177fffa7fff8800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3814647880) (instOfNatNat (nat_lit 3814647880))) (@OfNat.ofNat Nat (nat_lit 3814711820) (instOfNatNat (nat_lit 3814711820))) (@OfNat.ofNat Nat (nat_lit 3730403075565184336953318886020203099412601223102044047519455508502775094009036558205189185520463173529757112733066939597684517005784787127913342967579040936377636847183543053499603814448379605526915312119511245524830742703207757057285012991877630942856540644469141133459857902761212570786022155324698752811453652472377779444505173667632739207177830330603988468846309983910399862098781585444908624882433050875707041859973245654238425905957117944995703519939031719543861230118624138925197156733264927250300166330517332173428890450559380466022193836740052369759837948195865393213345104499098367440963813577230663068533483479873572988041378276371480926249233772315663284333060939961921113226646757326020393737190803129332136037520799242900964341002426115989914845642450298137275734318970702512608804894377946774065325908050254157695923835979712373350027461960402264397570960711082677168500774471346004328847180387471809616606703804387308567260334614385849162275943202701353971635812777057881158689038564659197993788576002106914727095772692679414751107088925355293897069193172728406994620715639255087931875660290352599401714291073022714806689742711299599344659236240883454286212231587833206003470371985522511239340058075292875112388971248892093221906330148407039138601098652997628485300129295726370130844912210678711698912147522493444236614604196484328414610051792507791721082651974246955074586440915363957042356039617208098121217768748654532576302092234347298609963904914394450308774404102351828007452478048244232452405155129451244062055423558263571900457282536697202318740980576441799303879384465910577653538189967203402834839200778766455889072713016801717876375758431181966854412363684672327109287624475265512802495248753024423315015228206772867636163462691736254766429842317455137495815066649921811158403764066955472826194062991915015678142719122468871152084288064543520275108838008112981773814408650365971527412177951240602753741771293510202603046075839830630310882503984648494796238536626776152674357359129993911580223884499852659790181602874408373212772445730124841075620979524577645546115772864474961317468210355384447319225102290848388671303995855296100641511616049241646109103470885912176712806711652688318052447136031775287380850957294283857780514144156515644621611174889049418216914386856240937746921916661900578345022800114072753967754116501575847998105524258944184046889653652308327591609226323299070740664282477678042298497382430310162264255979648431876070402622775078580209657002437579864879332400457972165778223886274468394252845795409245064082442732799264024281713779532698709891177319638370168070451540004718676796886912090308682946257742924230433948449413978399684088237646893398575928470343980580700139734372196586253030221430205874977300661112712363739438367803188199733219433684225885874550197898619620678076727296) (instOfNatNat (nat_lit 3730403075565184336953318886020203099412601223102044047519455508502775094009036558205189185520463173529757112733066939597684517005784787127913342967579040936377636847183543053499603814448379605526915312119511245524830742703207757057285012991877630942856540644469141133459857902761212570786022155324698752811453652472377779444505173667632739207177830330603988468846309983910399862098781585444908624882433050875707041859973245654238425905957117944995703519939031719543861230118624138925197156733264927250300166330517332173428890450559380466022193836740052369759837948195865393213345104499098367440963813577230663068533483479873572988041378276371480926249233772315663284333060939961921113226646757326020393737190803129332136037520799242900964341002426115989914845642450298137275734318970702512608804894377946774065325908050254157695923835979712373350027461960402264397570960711082677168500774471346004328847180387471809616606703804387308567260334614385849162275943202701353971635812777057881158689038564659197993788576002106914727095772692679414751107088925355293897069193172728406994620715639255087931875660290352599401714291073022714806689742711299599344659236240883454286212231587833206003470371985522511239340058075292875112388971248892093221906330148407039138601098652997628485300129295726370130844912210678711698912147522493444236614604196484328414610051792507791721082651974246955074586440915363957042356039617208098121217768748654532576302092234347298609963904914394450308774404102351828007452478048244232452405155129451244062055423558263571900457282536697202318740980576441799303879384465910577653538189967203402834839200778766455889072713016801717876375758431181966854412363684672327109287624475265512802495248753024423315015228206772867636163462691736254766429842317455137495815066649921811158403764066955472826194062991915015678142719122468871152084288064543520275108838008112981773814408650365971527412177951240602753741771293510202603046075839830630310882503984648494796238536626776152674357359129993911580223884499852659790181602874408373212772445730124841075620979524577645546115772864474961317468210355384447319225102290848388671303995855296100641511616049241646109103470885912176712806711652688318052447136031775287380850957294283857780514144156515644621611174889049418216914386856240937746921916661900578345022800114072753967754116501575847998105524258944184046889653652308327591609226323299070740664282477678042298497382430310162264255979648431876070402622775078580209657002437579864879332400457972165778223886274468394252845795409245064082442732799264024281713779532698709891177319638370168070451540004718676796886912090308682946257742924230433948449413978399684088237646893398575928470343980580700139734372196586253030221430205874977300661112712363739438367803188199733219433684225885874550197898619620678076727296)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece155_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece155_q852_oai
