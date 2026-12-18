-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece117_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:57:13.556482+00:00
-- url     : https://prove2.me/submissions/80fd46e3-a8b8-4c53-86ce-7102b3f1ca71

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
private theorem piece117_q852_oai : Chunk 3804339456 3804702440 :=
  certify 0x17a69001131435f2d386069de02fbdfde7ce45f140e04d402d0a8b41b6198e046e0447f8190874ef01cb025f3a311d0e1ec9c886b9a04f83f560d0d84288f52f3409c1f2fb0d6f41fe66fb9604e26b7cf6723d40a737240801ca801479c63e35eff5cec39b76a6811ee3526a63155557e45d3c08d0e2f39573bd6bd8f4a6813f4c7ee7be4db3d39b74d030137c5dffebe4f4665e58141b4000beffe251f64f4d01bc5b0287bda69e8fc89205bb49f4e0ee11125014701aa4ec600f96ec61b26380e660ddd3b078144d9d1c0a65eb6702ae8dda3c57960484b7dd69387472529ad340843ffb1cca1677ad9cf9604eab15a6bc7cf77c6d470263308f46ba41c61bae658110f65f3b3c3422f76d490245c9ec73b867b4b7f192046a7936347058dc794d240cc5d25fdf5c16d98822812bb88749b985921b7749007083ccf9be04fcf5f816cafc4ff6768b854fc083b06dd62fb7035df86063e7f985b6ad371d943028e2c0ef1d4e3f1c3a1806e67de0ad9097794fc0919c3c9ca9c4b6a8f3956881576d26ad93184c974101a46fc7a99d031556a18169e9389688c45993d027a98e885b027a3a41b9204f72ef1e79491353243026c2afb60fe450b69bca5811b4610ff6ee83624fc0946fa4e42b8bfa0e4fcd9e050136e7393cbb0bbcf2d340a23363f9aed2d047b1e9604c7ef122d97f3d97bf0277b6311c7f681c425a3813971f1b9ead9a3d1c8c9024aca180c9fbefda7a038be1f6831fba3ab69cecd54092b2860327efbf69e792d38f1d7e4eeaf7a6b72c0c0759af4807f26603a04af5c4af4cb72905aaed70293b1e9bdb70cdb71ec631fe03031febb94ff4b027e427c1750fdf2ea82036c87e8923ec4ff829753409178381c225e3e9c7148affcad7f5f97a954a4d0289571f1183a3f7b58205e140bc2813ae16123750823d30b1c09456fea0e6ed8ff71004ada5be5d2c28c0b982136c68923e46f6ea051af38ef0855a4df688117566c4c011a076ebeba600b6d78b8aa1e68604d2cc646877dfdce40a5bbddb0c77c59cbfa6481329bcf5314d1684efc08fbe5f1b5de81a121a8e053806588e8b573893f027c553d1b5acd354b686580e64bd81db885ba7ee9490260d2e5e25bfeea0bd625812d805ce1cb7d157830c078f2d796476dd5e1a9a960708c497fa32a2847e2324094b64ce84ec401e93e59a8813b06df1bcb64930cfc097d8b220936f8284b6281003909d9e078a5594102f1e7218ddcd2eca0a1813e3a53909166f871c100ed99a12ef4ac9519f814641ee9079166c9e34502769b9e3b662b61bbfa380254532799e897dce41025cbae957d67e4c63e8a04d9bfd3c048914abb7c70309d00e313cbef159a18100c6c6b5634cd95dec50276bbae017b8e3fbe1a3814e5c4fcc4ed7160c0ac90265044100c5fff8f568a032aa2edb8ea864ca4547022aa70c3bc8bb0b9d80f2b627eada763ed7e9c90251ca8cdf6901bba73a3814b0d862696d6edde4eb2c0ece7feee5de75a1d328e059fff1c57d9e0b65511400851a326f535d2de7a2813f52c7243e68c3b4a1d2c08028c801977ffd97ffd6800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3804339456) (instOfNatNat (nat_lit 3804339456))) (@OfNat.ofNat Nat (nat_lit 3804702440) (instOfNatNat (nat_lit 3804702440))) (@OfNat.ofNat Nat (nat_lit 12394915495981119844399585768072544420500765994483650386578011587378925923763623175119552706973392207020967119875037278003029579228937849440284937923571145526254688695022803057043096405036586847102932703251415055714784351568828615142408344079507404369685161199003223187891079425638546314312805534890187731254681714683706446177189363163189711234269179232144368838955522995042450220647286864082062174261769863900562971243460028187217479321064122775116702387073448001271384924480877207473815625402866779881643276742997209952952915520567843343173191766935884656519783897186740228790121518683230256718050116212996010689110198331341361172495033010017362619469766788093415546419300752447336024382565212322604859303680317988913083877644417297433906194690114613245667297165784116764753034710510084036077902621327777670267143987746872321065127030019204330990699771533073866117800883300030399932206482149892066953379348179114071743055175284501738000859542751424340726176449076046320170862240382828405917019240547799838766094355604051872035899850496557310879027607090982126385488477204202909882980134814558714534079317227687117054516822161141694475461153436295336682587473685164227834857444876334497086342322025902157223277128819649780281670006911714164992624833113397598535791817129878751151494685273188735396853265758893357289992851645238349766217767100858035578008306998050244263064676485938728136727757377321693602428357793404534962688189646073882842638717297186157742827046605124338107571938316608963542708277478170442841487493814277474283876924405153128976649622611814293105123125695148431294922340768875055557995744061707804417125592837973750426044603132317445502237515921087481048098436108838302991366023030694590892996657711963919560075161483841271018086916759723764641222255559102629289049134803445591307120638268038305024280466829578124624945383132275230078216998495432636056788335322471345874094650775006762008475162033792300168017611011716667366263122150845739715729302259070831657352715927901486635437986182673522717819884534258066884449745882915501219254992008447830447251815439295520298439612960132541885238076605304382870693142691287420158530263595561317510180869502616513851739139812247875107047827503248588043555280621938552106170464289803543116235121059708668469871445341004674542008710145055427398594437675324386600275055876874153846243761301167651704989953337775040820159829010194693237530877404283803707072008007517114823276708554673732716157658138404227844064376278270190949778722516556646252689057205606310600822533713769699363096005052132841429836559302740723490906977140894550794717372876553276435503178320469057219438077932276617879509962315165358168575754841837781055949980388961962282311081058455953026318336) (instOfNatNat (nat_lit 12394915495981119844399585768072544420500765994483650386578011587378925923763623175119552706973392207020967119875037278003029579228937849440284937923571145526254688695022803057043096405036586847102932703251415055714784351568828615142408344079507404369685161199003223187891079425638546314312805534890187731254681714683706446177189363163189711234269179232144368838955522995042450220647286864082062174261769863900562971243460028187217479321064122775116702387073448001271384924480877207473815625402866779881643276742997209952952915520567843343173191766935884656519783897186740228790121518683230256718050116212996010689110198331341361172495033010017362619469766788093415546419300752447336024382565212322604859303680317988913083877644417297433906194690114613245667297165784116764753034710510084036077902621327777670267143987746872321065127030019204330990699771533073866117800883300030399932206482149892066953379348179114071743055175284501738000859542751424340726176449076046320170862240382828405917019240547799838766094355604051872035899850496557310879027607090982126385488477204202909882980134814558714534079317227687117054516822161141694475461153436295336682587473685164227834857444876334497086342322025902157223277128819649780281670006911714164992624833113397598535791817129878751151494685273188735396853265758893357289992851645238349766217767100858035578008306998050244263064676485938728136727757377321693602428357793404534962688189646073882842638717297186157742827046605124338107571938316608963542708277478170442841487493814277474283876924405153128976649622611814293105123125695148431294922340768875055557995744061707804417125592837973750426044603132317445502237515921087481048098436108838302991366023030694590892996657711963919560075161483841271018086916759723764641222255559102629289049134803445591307120638268038305024280466829578124624945383132275230078216998495432636056788335322471345874094650775006762008475162033792300168017611011716667366263122150845739715729302259070831657352715927901486635437986182673522717819884534258066884449745882915501219254992008447830447251815439295520298439612960132541885238076605304382870693142691287420158530263595561317510180869502616513851739139812247875107047827503248588043555280621938552106170464289803543116235121059708668469871445341004674542008710145055427398594437675324386600275055876874153846243761301167651704989953337775040820159829010194693237530877404283803707072008007517114823276708554673732716157658138404227844064376278270190949778722516556646252689057205606310600822533713769699363096005052132841429836559302740723490906977140894550794717372876553276435503178320469057219438077932276617879509962315165358168575754841837781055949980388961962282311081058455953026318336)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece117_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece117_q852_oai
