-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece432_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:40:22.110077+00:00
-- url     : https://prove2.me/submissions/eaacf4a7-938c-480a-aba9-03742d473977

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
private theorem piece432_q852_oai : Chunk 15516563936 15518944552 :=
  certify 0x50e7736ab9b95c079b19207b08c8c1fc6a6bf6351403bc6f49d9be56d2f1b8e057dbce2f8afd4585df1401a999bb8f4314585e81e53d63b4a3160e08c1008874d38722828382463800f16101c1ce80aa370c04acc596cc2a5216e019b2eee84430bec98f140574baba2f435d2654628091c39e7d77c6fc7170c03986ec6e35ec29286081ce562483950a7a5a41020c4aff251cc8a257a017e3c461c381b107f040cd32c7d7004424471860389fab535986fc6e40ca8ad52581191a4f20807277d1d0cdb1f13900a473538343ff92f5f8133ab737cc9d509c0c1020e9777131cfa78db820066bfcf5d2acafdc157240105d4e1161a3f9a07e02112f9f9ccb82557c2ab3403486f56c65064c057e0258b604d99005023c42cb01da6a85127c96245df806923aa0047868f82fc0260557a170bb76986219605169fdacb839923702a9347326643664f7a079797f5dfd20efac0c301239fe5e8b6adb5cc169203251a2169cbe24f2f404ce1d397025cc5a8029d5a306d086b0c9231c0d02942a03388eda80579fbaad4e66eab5be6234c08829f092b021ddf75f9e630c3ab3ac029ca714031409d3a1b978ebe48bc86a803ef91b4c02140db8fc10c013f30ff0a2f5f805502075d86b27b681a4cd00911e7629c1d3df3c62f6698004c6543294480edbd4ec8d7032e362feb586027646b81971b17f5ac300dec5f2ad21949c9e9f0d75b20733ed96211ba16b6f17503e6b18f5e4a525f658051d93852b870fae828ead550258a6be21b5ca6db7641a5491263fd519c30b2c00e046564f556a31f7e00c82d3a22b9c8e6949f98d300a9e30d168650edb7495553b09ccf260620a92c020dfc1c42ef3fabd29370a6030cd1b5411a200b6e4e4693670358bb3660e38064e23ccaf5fa4229d3933459030ff5d48c930577a5cd9fde13acb1986bc500e5ffe8ad524a5e51bac678027b4bbabffa8dc148fc5b357c34dacb8a057c545b121bd6a4bb018180c0c06060302f517fe53712df090833ab9a04303fa66f0f517f35430097fb3fd0ee3b0283fbf92b6d804c7e1a039edee6b8f8654d3c4ea723d1c196de7801306222f307cbb4e61fc6d38207d2e406280420bba3c1da77104c1008f44641012c0fe18169e780229ff3197b8acd43f27e84716f1fd7146380a416acb92fff7702fc02acfbad1c9a665b5518e0730ef1a74d2a313c77c292ca2d086de8b39e01b74d3470e78537cf402213a94e042942bd24853a6025372ebc8e0dbb2df82fcc978ea586f8982003ce46936d733161a893083640223e84e34996685c7a236a08d35d9acaf730c0dbdf626ea3545b8c474b8a8a36619221973c0c81d25ae599d5835e804f7ab46e817900a70b672a59010b1c8d1130882571d9e2a0a1696dce13db54cb00aabae7623935ac5ed8125a699a02d3372c03d1f3efa8a41de684e2801c763281f7962e733a05535c0a38dbd21da78b65d088454cd695a28c268dcb004471a2af63b598fba440a8ea1df5f5d1af34012512e553d1902aa3e8e0094651b7afea876feb1933f6401a57ddf87ad6965c78644bc267347321560365d100beb9465918ce61b91fdc1dc6c40a104fb47009d17ae9091505e082c011225059340ccd00d7ab8a270fb0806218a018b7fe616e86b2442dacb23adf00c1c745652692a6d79f8d7a2e450d6814d8c9526b5407df4670c70f166e41db17afbaf35173e2a13c02a2e09c193155791b404a0510cecf999fa366db00f261286ac8293071e98e7d6d59e848a2c62c3008d4b5d80451631618046a5aec0228b18b0c02352d76011458c586011a96bb003893f64004833c2962c9e980569e7636d95facbb3314d3782b162a3c0578da6015a79d8db657eb2d00b534d7e482334c198a05563f91362caab8ce101a448b051873df920199d98b7ea2acf3ac584c4d5246f96180134c7c92a0904526ff4648ff391ed85fa20199e757161eae82e372d220fcc3d000a70000b000c900007583897c3fdac6fbcf612c0b6f610a64d65530e678e01c56576be19a45f4f408006280055800058000180004800028000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15516563936) (instOfNatNat (nat_lit 15516563936))) (@OfNat.ofNat Nat (nat_lit 15518944552) (instOfNatNat (nat_lit 15518944552))) (@OfNat.ofNat Nat (nat_lit 6873841222433055490613124420830924478812901467775487927156475127875549023743771866598203543102423913860777871885405356482851864327509192031574731697112719228458029935613737151610698364512837601446864311191301192035693086662661637890559649887075247954007716550614113199243279418783902176735708154463442812390666683550795564079033569450633568518834171174942540893998609602355208005500927791638224324376080767252610131096674809855044984960050707340702508342728545582565672884452925781274479607102437045212789636572649464433456965184263867949081219470256589834223873550847607615651596619465350033943941683645031780195138962943978427035303682584827534637353765853908035657598371777488075257930393200834297868895494213695657153831174116752065163561127514665467899470038316931769525607881520388615427916157475901430270186518186378520177598318902800617422294436596782542658775722702388797098235238207858346650496192603483798476672386693128833005122194758131877834212051441332443632093246092335072674231541717496284085475091490774973156518883133194404039121376454849065901523803783275983117854302749195326119158639376435518180658003140475930103845253539893880012346104168962830086555582375238123819988245253556949373638312920487070964217744519207439127847030539858813978193400641365700217480449285837176604072904147520859250474361533153069181451012282497556772791674833946527645072616020920288171558992777996940245084268348053813476614550873953176000822492949018825046837819940483425794434146768025574126455193823687617502344668982788288795838111263014454501501770918014619560581717740248227127526176420071392380999106125957949482026503397643008036216506751713194453960429685519462598051880513643133624563668720508053508026733915323844047780219674969511179855297877258665090976151920204884009847909061581902647848554703221962953298690641031719410955943075178812843069856446543654388423685032010325411097792577285143976723080088724694810412753713467530046147399948678989030228850600984695906527903767535398615904935476721251323958510726512790752218207312357556688279498653483947666550202488592682521106854091582244504013598574947753843289050501846863728852450218696609484156210366902448445481655010591055490594808972544912195826440623012706782542452810791404199755156066438217288235286024905301674446970197273472494032303998921221402080236688073648023872617144854587539344496672090298406553800498921615327982947422492863108945406783372681962932442124387326723462930736562569290473592016601646798271702107769987206722424007083928130801378714370673815927508342612094109664133015447301671110905664080766939221805136488120786961567125620353360605518982004942130010646968026215592912966200402586966276486034765169910794864754921780822748202574125608716934768642220023874506111427154453940408324023065226464672504157566482619758088660156389496528018033475097091608731875422045762703214186349063503648480067072943911565818244014025479801500480953344795629357992858633126261051267231490337195707710492387140812148881439167900818532925931888875186292321316164732269298417427692567869652094499592063034061963471997556293063871385744998373549515410672194194320238648709876595582210779773450888601996636167583551861712249168553907087629934112222201677425839674245554914379039553924176464202824000307378210577661861783310629211761401318556033009901679387031321948321366028042438254929679738037256378925336229334995866986881746986172746346448457215466640926896412893410512772746144203027750444481950985538677918681601756288400365131758189128141983949983600744304007970819) (instOfNatNat (nat_lit 6873841222433055490613124420830924478812901467775487927156475127875549023743771866598203543102423913860777871885405356482851864327509192031574731697112719228458029935613737151610698364512837601446864311191301192035693086662661637890559649887075247954007716550614113199243279418783902176735708154463442812390666683550795564079033569450633568518834171174942540893998609602355208005500927791638224324376080767252610131096674809855044984960050707340702508342728545582565672884452925781274479607102437045212789636572649464433456965184263867949081219470256589834223873550847607615651596619465350033943941683645031780195138962943978427035303682584827534637353765853908035657598371777488075257930393200834297868895494213695657153831174116752065163561127514665467899470038316931769525607881520388615427916157475901430270186518186378520177598318902800617422294436596782542658775722702388797098235238207858346650496192603483798476672386693128833005122194758131877834212051441332443632093246092335072674231541717496284085475091490774973156518883133194404039121376454849065901523803783275983117854302749195326119158639376435518180658003140475930103845253539893880012346104168962830086555582375238123819988245253556949373638312920487070964217744519207439127847030539858813978193400641365700217480449285837176604072904147520859250474361533153069181451012282497556772791674833946527645072616020920288171558992777996940245084268348053813476614550873953176000822492949018825046837819940483425794434146768025574126455193823687617502344668982788288795838111263014454501501770918014619560581717740248227127526176420071392380999106125957949482026503397643008036216506751713194453960429685519462598051880513643133624563668720508053508026733915323844047780219674969511179855297877258665090976151920204884009847909061581902647848554703221962953298690641031719410955943075178812843069856446543654388423685032010325411097792577285143976723080088724694810412753713467530046147399948678989030228850600984695906527903767535398615904935476721251323958510726512790752218207312357556688279498653483947666550202488592682521106854091582244504013598574947753843289050501846863728852450218696609484156210366902448445481655010591055490594808972544912195826440623012706782542452810791404199755156066438217288235286024905301674446970197273472494032303998921221402080236688073648023872617144854587539344496672090298406553800498921615327982947422492863108945406783372681962932442124387326723462930736562569290473592016601646798271702107769987206722424007083928130801378714370673815927508342612094109664133015447301671110905664080766939221805136488120786961567125620353360605518982004942130010646968026215592912966200402586966276486034765169910794864754921780822748202574125608716934768642220023874506111427154453940408324023065226464672504157566482619758088660156389496528018033475097091608731875422045762703214186349063503648480067072943911565818244014025479801500480953344795629357992858633126261051267231490337195707710492387140812148881439167900818532925931888875186292321316164732269298417427692567869652094499592063034061963471997556293063871385744998373549515410672194194320238648709876595582210779773450888601996636167583551861712249168553907087629934112222201677425839674245554914379039553924176464202824000307378210577661861783310629211761401318556033009901679387031321948321366028042438254929679738037256378925336229334995866986881746986172746346448457215466640926896412893410512772746144203027750444481950985538677918681601756288400365131758189128141983949983600744304007970819)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece432_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece432_q852_oai
