-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece418_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:39:43.608361+00:00
-- url     : https://prove2.me/submissions/04da6791-aa2e-46ae-9534-377cd20d3de3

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
private theorem piece418_q852_oai : Chunk 15372804500 15376369864 :=
  certify 0x3b7ee5f34e34d18a3d00ff2af454f4f7086c7d920687644c110ebccee4035884d809d24f25c81ddb28a7f80282b8ddc500e4a95f300194180bd01dbd6d8082e1d69abb8bf138f47130b17ba8431e0788a065ba32a488beda8e3cdf975d77ca956ea650d26806017c065a0f861a870c092d638b30136cfe2727e6807c8163ef80924faece86045902f60a53a422f415b790005300019000d500015b171a16e72b065a9c4f2c044cfe7a07f940cffab19600325c38bf390f10c3f01ccc71948dccf857f4592011584bca0d17b54828d240600b554e3df5205d99a481aa0d3b516231b3a804c9025a4cf08e4ae3c947a0229ba2377e63a2a87732403e1ac0d59b62e020d5e4819c3ded69249d88e2fc06b4920a432ee22fab8606e2dc5ff78e6f5faf0408f3d401373c994d4b860530732451441798b1dc703f48cc3a496778aa1e181e53a5f7fe89d557930c025452033c33cd02f08604e0153ac7fac8b0efc301c0421363b860d273a1815fbb560ebc36afabc103e3a347f027a103fdf80a0e5633f06fef38ec06cc19edce277e5ca08600b1d88940163082ac1a73403ebeda9c2abd83957e00e08135f8ed81f6cbfccb00afbfcc0e21c01ff9f819a60ba8e0c97e7ac9632c0fb930a9250c7bd6e01bc088d19dac1bb53f02825e7ac2fc30b1d686380e6cf4563d8cb101abb4901ca018d169e45a06b27a0906abfd44e48c7015e9eb5c84cf0cedd8071ddc6336aa45368df1c03e5abfd645ead097600f403280f0224f2bb00cdcc50a7bf723c2fa8a052daed8d2892b141cb14034f470302616cbd193b2c0ae019e49941bd7b1e2e3f903dc04ac78609790ef89e03ce5824db4796a3700dcf08e37590c87adf788f3b203ce5824db4796a36fb7bc8614c093c5a1c5ff9a01c2cb083e004933dd04044182efa549386600306a160966d602df1c700362be5956b21051ab8a1a206c92cf967427f4d3ca79e91023790d502586023f096c5f5f2d16cbf006556044a6d162ae17b9201cb424418eb32810f40540913de9f6ffd29932480750a392b7e52faa4cd1625503d0bb92a55929597240b8a761ccc759af41004e62b81075f91d72028300e231ca836ef5770672b8c83dac801115f1c07444dd9ea5bbeae76017a8b737f594cc9b6c2863540ac1928263fc0d65bb76f0fd319443c9481140353056dc3a0fecbbf3d05a602f035f25671fac38c0f67e6d6ee1b1d5986013476068b6e19bfbb027530f882ccb44f2278a043972d0d908f643700ab5f0d630d626f1ece52781db2f0ce92951cea2f0c02a3182c50dcdb14ee89b1a6069c6d383141dac36c1bcf163ea21912e4e281dc65553b86bd02f310c039973380059094a40285431b6001837f7cd484477bafc676f0daa235e85570be58072e35ecc9002bb8800698000980068800418000a8000580003800018000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15372804500) (instOfNatNat (nat_lit 15372804500))) (@OfNat.ofNat Nat (nat_lit 15376369864) (instOfNatNat (nat_lit 15376369864))) (@OfNat.ofNat Nat (nat_lit 1141641742857740988457165639758272317569411843132546447750215276732862270143645333374655354666950854375896872542401645925663293537001101850332619485673676683882830987522453554842334714978658374722287981089411252710257955173211360955512942893870605725859262397603070347586428585029433096093164781054068516370009327305457673471383830446376878546207835552622331369223242224934775773860554413449152739515778909767230175302388674269210684059946410025630968119725417465618312618156793965959110051040909961699351409822471227792810310478015266727427090862639842758335339051382804630081511077400769095212230438635841489635703954939040898387431675835421189144973406630214511562769805809767971390252628378206721604467194610229653505161763117755650726735522753412155005442502402398275199696864855082147072741020403979595088076833529909197037051437158307680679836046853927019437793967311308709004230528714482234513065193092260998478491516902530297051900556280585817725009469755527114470853764411572997150221217535811809626409440013963194277658031433127817176430754212893667178413070738739082764660262135067538575239815509701624330485738822647728939253168062146414415968515603854922380763583625575914064107137011168821598537075000879329902368131019069249655045204330204379553062179013521949433522550862758152782305802311794420104955565338783009085207119592351330449421414526012053855808238670730082699258813932360475370283494062588391610650158034613435056998370013815227079539848922895440977883842317850493374587278861576874646228128089627197280678163807990664150541172051158073952923412270780184132993386837628201711811306096812364137934268883535504430101703422506935824807873462934249044033080832998269705613841111623035296891388604205792888326286751033373690818672243847359352456114084684654176089281134271433387369770313929904314188250093109176834669032314332116378677261715293515017926887279796846178186580775264632804780607327405509607612952322159693327191527504347941047092283342171115666850988909904390027454138339314756893382565709077855743362599110092552217086796426704431397383193706725967569105912188555987922044257381009038585501818245601016846959441314904570608909459082513659520368296545301703636281341838415225384517169245761050130705114362410380186105833606159213382004614468973124312207357757007311078202436717943625446456197691303603727248924560390607988465235343736172961104414998519553891634194008564496767323773653032685602707960501925138076576710962346752643699508803796995) (instOfNatNat (nat_lit 1141641742857740988457165639758272317569411843132546447750215276732862270143645333374655354666950854375896872542401645925663293537001101850332619485673676683882830987522453554842334714978658374722287981089411252710257955173211360955512942893870605725859262397603070347586428585029433096093164781054068516370009327305457673471383830446376878546207835552622331369223242224934775773860554413449152739515778909767230175302388674269210684059946410025630968119725417465618312618156793965959110051040909961699351409822471227792810310478015266727427090862639842758335339051382804630081511077400769095212230438635841489635703954939040898387431675835421189144973406630214511562769805809767971390252628378206721604467194610229653505161763117755650726735522753412155005442502402398275199696864855082147072741020403979595088076833529909197037051437158307680679836046853927019437793967311308709004230528714482234513065193092260998478491516902530297051900556280585817725009469755527114470853764411572997150221217535811809626409440013963194277658031433127817176430754212893667178413070738739082764660262135067538575239815509701624330485738822647728939253168062146414415968515603854922380763583625575914064107137011168821598537075000879329902368131019069249655045204330204379553062179013521949433522550862758152782305802311794420104955565338783009085207119592351330449421414526012053855808238670730082699258813932360475370283494062588391610650158034613435056998370013815227079539848922895440977883842317850493374587278861576874646228128089627197280678163807990664150541172051158073952923412270780184132993386837628201711811306096812364137934268883535504430101703422506935824807873462934249044033080832998269705613841111623035296891388604205792888326286751033373690818672243847359352456114084684654176089281134271433387369770313929904314188250093109176834669032314332116378677261715293515017926887279796846178186580775264632804780607327405509607612952322159693327191527504347941047092283342171115666850988909904390027454138339314756893382565709077855743362599110092552217086796426704431397383193706725967569105912188555987922044257381009038585501818245601016846959441314904570608909459082513659520368296545301703636281341838415225384517169245761050130705114362410380186105833606159213382004614468973124312207357757007311078202436717943625446456197691303603727248924560390607988465235343736172961104414998519553891634194008564496767323773653032685602707960501925138076576710962346752643699508803796995)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece418_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece418_q852_oai
