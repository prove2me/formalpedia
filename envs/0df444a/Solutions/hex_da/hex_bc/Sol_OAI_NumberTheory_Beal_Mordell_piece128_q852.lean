-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece128_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:15.355272+00:00
-- url     : https://prove2.me/submissions/0f20923c-a41b-47c0-91aa-fde3d9fba00a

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
private theorem piece128_q852_oai : Chunk 3808005876 3808195156 :=
  certify 0x1a40fe410378fd690545268110114fe71e0189b35149021bf992764e0f28262a6278123192a3f7bdcee64145036e81acb9e27581acb79205f78b34b98334c041d14095433953d78e9745d42e6812970089eee76331eba52c0bcf5deb95d52e9d72c8e06ffa9924bab234b1b5140624fc774f8a9019e56281038224a769f945a4f450233f6d22b2a2105bbfae5805232f1154f8f2eb7b45021a2d5c6ebb21e70c2e6581195d24526980dda214502703da00348325b6c18a019c3e0b9c7456f785040ad95ee6d4f31fa161ae48153912f9afd69b2595d1c08dfdf98f956c4b9cee2811c6b5ff49c2602455bd2c098358c7ccecc195fe66480e9ba0d6cb30605d0d11c084aeea69fed6412e9a8e064df72835e23a45c81140ff84d74780917e1fa08133aa6c073df9d0d25d1c090956e76f53fba0f6a280ed72a585579545d470c0adb6955176ae12342a281875292eca0d865a2fc09a010ebe74dd80e7ca2811913735f2a860973ac502e1bc9cb394ab2cca820503839f2ffd6fe6730407d8a323a56213a554be4816f1b9bb7e64840254f34d0273c4578f947bb4f2a180a96e40f87c44781f9732c06954177587239c8f7e04935393117e861a75a52409b83938bc203c191a0811a0067a07e3de3a2f949026036bb1331647dc89a92051289f16a75dacbbaeb4b0216f0ce6ea1a6eb99f8108b15c9d7924a64bdd1c0a9c944f247e55d3e1c696064e2d7710fbb1491ae47020025d433fd4cb47205b14442d3e7628694b470271926c4e1059e039f8189fae3fa5ab41e6b7c502daa2746cfac88cdd8128ac7e20f817899d451c06892d48253ffbc3e23a3caa8125e48db64e0955b3cfae962ab337350d64bd8a04e73ceb83a6070572f565440b63331e9ecdd98b27e0384946244f1077c62354b0265b3b3a9d02851e8f8a039bc7208550c3be0f249cf5700c15d2bdb3451ecd432ef6a7c4fb1376554f0286983d55cbc3127ba18136a230f8eabe0f5ddfc90242001e7f0fbbac718204ca716a7d7cb98bd79cb4f029355e0546d648f59aa381659d56e6521a73501cb6c9496fb1bb2c0d322a204ff42b116592ad66afe4d09b38655f1a18134b770b0473b9b64d2b37d4861455ed0eb4bb7510445b3b4bd7b7f40cd6d952b44024e26ab640b0ff858e6b91565c7f2aef95ad93e1910741029970b3a542166205c14e2268dfafc314da0b9d4edad08a04af8f97cf40153c0a65c2ce95085986f70f0fb659a7b658d8ac902ba1c3ac3f4fee1b5f81345358777a278b3bfd1c0c1198243f86e4fce7e04ef21d11d6d379a833d4cf02772ddf62cb53411f618144e0304430e6b64c9fcb2af6cfc9473581bd8da0dfa1a245736477c9e96bd077850404b5409eff89a419dddedc7b46936257b7cab1c0a3d1510312cdd1054722f3b9f812ba6c7b7fe466cdc0a641dd26fd8d43268f8e04b8efdf6e1449886660920d7474f504a0e2a6bbff36a72adcd7fd316b3abac6821ae55d5c08bcbf95f73aa561c7d4ffbb3c0f0d1e41050c08f5cfaf6a2c8b9a81334e46883c2d1f7d931c095bf77756ecbaf40cc64816e0630b3828c181bd025370bde6f97d7a315da5817f1247afaf9e9a8f2c502aba8a7eb783c57ced4a58144186bdba50310ccfc0a4d9555a8b142a5c4179605a2fe520d8cd01dc3f0270de08b0de738c213a69a047adb8bae149b63d3f023d2d2d260f73cd08bae5813703534ff52e1bcec095d4964e8b427fd9c6fa6814ac5478446aa44322c7cd0247fd736e2e28352553fa781188d68678350ea1cfc0e6736e71e574b01dac6481496849bd875b361d6274d01f7874bcada1c3a269d25810bcc2b0ac1e19acec103c2b36a5cfbfccb8dae92025a61773c9fd6cd73f01bb12e72adb2617fdf8138481c56e263e817d0c0867bc84272108356f8606f2174636cead9e95040df42d2dba7b42417604243849cfdc18bc154301830b92953d17b4038204ef6d1cf1c24877f9d140801ee800e97ffe47ffe2800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3808005876) (instOfNatNat (nat_lit 3808005876))) (@OfNat.ofNat Nat (nat_lit 3808195156) (instOfNatNat (nat_lit 3808195156))) (@OfNat.ofNat Nat (nat_lit 1148216127367020148369848678650330316060821047885067686586108625811158306653580705804755704113034754673514507471302048263901835379890797518288929108609585159269205709544236042268853478907426716053184756270277984153059169218248390639731340062493249249502098787482745615294492190141671597240487102860937577312201331982835134469361050611415277862110962971880662467409633978747415663953017682881846843519266816610900250648847833703574601357160747926478760520117308142740998556625224992228985452721795010224890255945858617986317473128819020327026414389777874531382220243606717826728645682625267006261071045268160238371026178867323923978173755917503073674767390222077257045654584631992222260439308789932027526499028616139569977155797223129173749086554007740369158368756701445297367638684439027509168527255760116613497927109578540910753246850516369591391908011362221173882913651535791055236601256665771910761064620909436758328977292582662525274993983045297041102309652285881062779758307033343325265469637912414239210724155651542239234266595115191446946545074226382068578522516238603816395197470496222215662966100475049600447580161719759369690071588067633565217555335427068462264597580336007028122751491210219209976773262437376279718812236033694790266881333014428958508374340724631842014137653458984745861362116542186620317968048712551794165653294493775424409346329638908175737793574333223782096206806858214768953719178825422466809070020214524406078857460156061630702830901576247078288282125113573083959482411312451163518288213998538235164111911839269015259622406327607957660569484092889747367479042498303883038201383685547015517821200670407109494495262271694279180230893561196763987249024865513646501279327453849536854364931898381048458958393513598879202657611676081469049035882529067407888268643575815007440767045453538850710221988078914945979626108562833938748043202308431413371775832258417614103348737821622480234518274816624143733514475230631284967387496424103125621999199683672675881216701035736628299360855491414803542017090045546680318537629343836519396824557763966216327149530964790221471576617546195731842337452800584377746166944898669461621701257428557526320415494049332570395539157479143449138706384902601721659988118487050054994307032107997720985002812062897689843384306956917289061869746465385141506313217586267122598308727289259104980974983505869941354358061457158689075208518487356135423643114764125295402399705060056501570045499518108405261584133887036562598198255813842098489683623979027121867542003155278926541447121309503450289194579967590141971643822981852968496653285809901078754730231097139424075060831029333789799799110771351430130540521094357409457957588172617768307231728325410401350139648154781065024329113650547603600223349992499818908834395225712231092777221499664206666993128852575469931205170298802902875720005343852694053553287145291956431449407422718663986749166136188436240655195414785910846753497335134511403151299317863718698470681820026533453481470110532280293202260611174522453408607478246385999506702941030133868124883747868390304437650978399604486009654449851134990178696479212284738926249090360091198160678560922220101712970743762905318083614082162965153361746914491473240861186233248818875592758571432864407797670608300564943965941029276296081997755966766403784810290372402940130987441161396350670243621036261700811002616197511631177297370076316383612229831661478394083008128376339255362404121500146102123489662058007852340477952) (instOfNatNat (nat_lit 1148216127367020148369848678650330316060821047885067686586108625811158306653580705804755704113034754673514507471302048263901835379890797518288929108609585159269205709544236042268853478907426716053184756270277984153059169218248390639731340062493249249502098787482745615294492190141671597240487102860937577312201331982835134469361050611415277862110962971880662467409633978747415663953017682881846843519266816610900250648847833703574601357160747926478760520117308142740998556625224992228985452721795010224890255945858617986317473128819020327026414389777874531382220243606717826728645682625267006261071045268160238371026178867323923978173755917503073674767390222077257045654584631992222260439308789932027526499028616139569977155797223129173749086554007740369158368756701445297367638684439027509168527255760116613497927109578540910753246850516369591391908011362221173882913651535791055236601256665771910761064620909436758328977292582662525274993983045297041102309652285881062779758307033343325265469637912414239210724155651542239234266595115191446946545074226382068578522516238603816395197470496222215662966100475049600447580161719759369690071588067633565217555335427068462264597580336007028122751491210219209976773262437376279718812236033694790266881333014428958508374340724631842014137653458984745861362116542186620317968048712551794165653294493775424409346329638908175737793574333223782096206806858214768953719178825422466809070020214524406078857460156061630702830901576247078288282125113573083959482411312451163518288213998538235164111911839269015259622406327607957660569484092889747367479042498303883038201383685547015517821200670407109494495262271694279180230893561196763987249024865513646501279327453849536854364931898381048458958393513598879202657611676081469049035882529067407888268643575815007440767045453538850710221988078914945979626108562833938748043202308431413371775832258417614103348737821622480234518274816624143733514475230631284967387496424103125621999199683672675881216701035736628299360855491414803542017090045546680318537629343836519396824557763966216327149530964790221471576617546195731842337452800584377746166944898669461621701257428557526320415494049332570395539157479143449138706384902601721659988118487050054994307032107997720985002812062897689843384306956917289061869746465385141506313217586267122598308727289259104980974983505869941354358061457158689075208518487356135423643114764125295402399705060056501570045499518108405261584133887036562598198255813842098489683623979027121867542003155278926541447121309503450289194579967590141971643822981852968496653285809901078754730231097139424075060831029333789799799110771351430130540521094357409457957588172617768307231728325410401350139648154781065024329113650547603600223349992499818908834395225712231092777221499664206666993128852575469931205170298802902875720005343852694053553287145291956431449407422718663986749166136188436240655195414785910846753497335134511403151299317863718698470681820026533453481470110532280293202260611174522453408607478246385999506702941030133868124883747868390304437650978399604486009654449851134990178696479212284738926249090360091198160678560922220101712970743762905318083614082162965153361746914491473240861186233248818875592758571432864407797670608300564943965941029276296081997755966766403784810290372402940130987441161396350670243621036261700811002616197511631177297370076316383612229831661478394083008128376339255362404121500146102123489662058007852340477952)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece128_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece128_q852_oai
