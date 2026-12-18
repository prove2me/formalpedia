-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece500_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:42:30.278599+00:00
-- url     : https://prove2.me/submissions/ab4ced75-ab4a-4a6e-bd35-978513ccf033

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
private theorem piece500_q852_oai : Chunk 22730879348 22741715848 :=
  certify 0x1e70026cc3edf06befa2818127e87903f84f01031c099ba96b669489be22860249c620df11a82d23040eca3501e80536a9c9e2806c88453eec62c4812f1c03d4306f172b87e7e0e281000230000d000770000dfbfb783d92dbfac12f72c0c98a6762d44b541f66280c0338bea2e7aa0c8c9c90220ff4e5532eb5feb820171ae80f8a51c3145872403ab1632de355a262298e066615d254ed0379ecc303d8bbad43845fbf18863806c466adf98ce22c9cc501dd9339373d0fa117a02c0041159a23d167b4b2402e5e5f4ba80d76f7878e04b710e5117a8e712cdc7014180e97c15cebdee8bee7c50034f3dee4bd763baf82016250575a8aa8ffaaf14062dcecd1bf8bf51e58600d775d7b500d28c05c300a6e57ed2868ad537a00146c9ff65d1f031bb140c3b8e453449f76f05e2809cb9cb735ce0e2c7b0c02fdb26ce076338a37e03dd1bf74abf3e2b700c2cc0fd71cdc34f7a07634cf30427ff4fc9c3005d78e79564d02477a0160d736e45c226a79c301914b82b2cf082c9fe18071fe676183d961b46c501c500ebf55568b797a01bbc949878cc74ae40a33ec1715917ddaae08053edb59931849773f0c0f3473da28c96fad2f8604001ec0002c001fc00029c56163653802cca1d140c7c78369c928404e3e280d446ead0bc544d5c7f32c014bfdb7b75a71a811a49601c3bd28cfddc883b82b240d7c77be62c40f636800960353f3b9ff3fd09d6c4301b3205db5f8188bc157a5809f2533dec284be1150c0599d280e7406550908e48176a9478e98454a6fec490003998f5172c32b0002381f8ae86a6577b91bdc1006db88582d812b0f8263807746da0b654d7990dc5035df63eedc37dbbf126380e30139f9d136cd3efc0ea776fcccb2e5a1720814115580be4b6e52110c0506062579be750d5ca5b4b140d9ead9076566e0a2e86022e9c296fbadd0c1904047d3d2f4a90c36117e06875299253699aa6504077fdccd4c13f72f7a080362612f40f549ce8c101f9470ea33df6305a820649df770cf765b709040d2e880397c036462bab6681d226deec160bb14efc020ab9fd0f3a3e5ef958e0773b4238e748c56c468cb02a8af930f6308b3d1f80299b597e2156c11dcab2c03715372288ff3901e80c66513b12e08737c8064d00e4350034fedd1fb1f80691cc31673faf453d0115e253250ef11477a056497a3dbf42e823af04b03715a0e30917b2c39a7920488abb53b98bdbccf405b61ef261c79b481b3e481d3f22c363207daa1691c03d8b72492871ac4a7e01cf2ca835ef62d5d3692407a60060d08dab3dc8024f15f23c3d105ac0c500034282e73bd43add810008300009000850000806af916fa174f373b7c9004572365e29b88ee34de58013fba15d50ca11405bf2c01d52b30da6b41b9698603f18abbf6eca48c2bf0025761eeca9dfb0998204bbe3a9bba192726fe324027d121115251ab778be4802f705ca3c7fc970aa31c079e1a266ae1a1dc0838e005352b1eac183064371404fb16eb9732bb8efe0810e2cfa6f49d50efbb0c0d42fcbfe647cc0a18d8e03bbafc52533b677b1c303797410db070358d318a045978f9bd067193aac3014f1f2c5bc8ba53b5f807b6320394b161554f0c0314ac9e559e89d9de0813554183b7307f06fb0c057f06743a2ac7b2698604210bfab697cce06bf01e33eadd3edbf497206518b0868ce354c2f40800428001a8000f8000780002800008000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22730879348) (instOfNatNat (nat_lit 22730879348))) (@OfNat.ofNat Nat (nat_lit 22741715848) (instOfNatNat (nat_lit 22741715848))) (@OfNat.ofNat Nat (nat_lit 122632772006957520111814802186157163364301250106691683773552640282793950309047445016582928339603055505654681068911586152628658364975414868579875631764101394989301683703754997252622719468075812638012913306989136401524368791142980237058969985818419532385187123414101087699105060474663445534662992619538561228277009934949844918691834655045953482059651709510584414744515696676724644805399271388742388632098353373938579960452519926128913951177287300022922279082597517188345494540693403280520853559722897137516678301862282664294278826472765388991593722390390614281426532656900410552865608599456521518403530956906851973039981370922349209405295666449196894722701134102042079458401427388386023424904934551748193899917733825308177763615195414744500884158630195197156748731122069811139284968557604175792568333687254324871430391945834606327669024462936677710104103913172592803597677755918953102374183327984516335678222137710599576828642389656383833965122347747235915787726167330068832559576168200043605418527372469264198071586632015478279245589713174742938639983088222912512175021834355547300167429111354222259988315343624170199648961022453178280318725706412548230133267013639802942782100511463908020076921156548645486875638843805353264617995381601823522354934969067348934117764849082120993865158581708848202072983837915087757718990902848521048833324346163604322848360941192678259012578795850778973091596279447234497248829327507499148846378565736123300477219701707822112350296101011451716303847320782354197312918879713628406661846962415606192097160418198712637635026156730682799370325328240837610528409113069233552611278539452405027105064376571688686444050759784307934970555424767736999047431119829564730334962605428123011726835970311885065306030554401276942786090333838338356826607128033407085137890777832323341462754416703347947150862544936471803415991924013138448916164677134712881244720000720947824263230622988860895710997365741739574575375711852076131352441287625286688879186262873963713754353977104688228858036461669949586807131347591010569756346516663963164604855364947778690117932872259033115234041559391695920681996718864101786303114657070888041559326496431386547509429451715017159670568275465316458069346182745759328551453922537300703992100968307756860478740779397007147998135100225352074125353233568357936457773813898745180172905442847326360746848850853558480874904198787456471964624512403124282725287644268808053148187688398008244307939769835787481543204943807542070160101195930083270773801237158273002489029047198684693305557690757695222713773599537466244442046010376387951217813562788126958713953935246206262925241837439007292210915307783780602439536683704973084212194071546830743340099597785421447161605373520473160087324430622103093042188848786893811268342736602728084964003202028282492975278925375778725075042909079964155137343128599689305664122329136666830361252878727595724427557745444578671905666884437936626572148277313272018153643894175832364296509947544464963158655379177477) (instOfNatNat (nat_lit 122632772006957520111814802186157163364301250106691683773552640282793950309047445016582928339603055505654681068911586152628658364975414868579875631764101394989301683703754997252622719468075812638012913306989136401524368791142980237058969985818419532385187123414101087699105060474663445534662992619538561228277009934949844918691834655045953482059651709510584414744515696676724644805399271388742388632098353373938579960452519926128913951177287300022922279082597517188345494540693403280520853559722897137516678301862282664294278826472765388991593722390390614281426532656900410552865608599456521518403530956906851973039981370922349209405295666449196894722701134102042079458401427388386023424904934551748193899917733825308177763615195414744500884158630195197156748731122069811139284968557604175792568333687254324871430391945834606327669024462936677710104103913172592803597677755918953102374183327984516335678222137710599576828642389656383833965122347747235915787726167330068832559576168200043605418527372469264198071586632015478279245589713174742938639983088222912512175021834355547300167429111354222259988315343624170199648961022453178280318725706412548230133267013639802942782100511463908020076921156548645486875638843805353264617995381601823522354934969067348934117764849082120993865158581708848202072983837915087757718990902848521048833324346163604322848360941192678259012578795850778973091596279447234497248829327507499148846378565736123300477219701707822112350296101011451716303847320782354197312918879713628406661846962415606192097160418198712637635026156730682799370325328240837610528409113069233552611278539452405027105064376571688686444050759784307934970555424767736999047431119829564730334962605428123011726835970311885065306030554401276942786090333838338356826607128033407085137890777832323341462754416703347947150862544936471803415991924013138448916164677134712881244720000720947824263230622988860895710997365741739574575375711852076131352441287625286688879186262873963713754353977104688228858036461669949586807131347591010569756346516663963164604855364947778690117932872259033115234041559391695920681996718864101786303114657070888041559326496431386547509429451715017159670568275465316458069346182745759328551453922537300703992100968307756860478740779397007147998135100225352074125353233568357936457773813898745180172905442847326360746848850853558480874904198787456471964624512403124282725287644268808053148187688398008244307939769835787481543204943807542070160101195930083270773801237158273002489029047198684693305557690757695222713773599537466244442046010376387951217813562788126958713953935246206262925241837439007292210915307783780602439536683704973084212194071546830743340099597785421447161605373520473160087324430622103093042188848786893811268342736602728084964003202028282492975278925375778725075042909079964155137343128599689305664122329136666830361252878727595724427557745444578671905666884437936626572148277313272018153643894175832364296509947544464963158655379177477)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece500_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece500_q852_oai
