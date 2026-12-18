-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece513_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:09.592144+00:00
-- url     : https://prove2.me/submissions/52d027fa-79c3-43e7-aad8-b8bd2bb8c814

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
private theorem piece513_q852_oai : Chunk 22881766492 22888997628 :=
  certify 0x1017eb7b1d74252236081926b22a58492281e70c0463e01c7785fc072386078e8c3b08c641c4abf033ed5eba53d7ae74b618079cb57405783f5252c500f8470d00adf7755818a04000bc00061b96dfb69810dc8f890cb015e4c3c37db90995a9992061dcb093d1aa1ea600724032cef99df43a2ea132e48062a2f4cdf9f06c63d03662b000e24efc03a463813ce1b9d65100d5dbcb1c05701161e3231625f7a28198e86af4dad46d47345032c9bd0699cb6b524f8a00fc89f38863bad9cbc300d0bd2c8d93bdece0e8a065e38557c586fae2904000588e3f89cbaea22080cccb8178f0d8c500c100120ac483cc289cec8206d31120f47e73551b040e8124122192ed4537e04002240005951654edd52a29f53b1404b31f5e1c7003c4eb0f96003554d87125e2358a29cb011713f46f631cfb57a013bf5290ad635a4485bcb00e3f8f14d6fe7c33de18084e334f08ae8947422c90330b62470d6af66343e381bd29a565247fe9bd3b1c00a056d9b39218395e38e00f532c77cddc597f2d32404501094995851cfde80706bd4af40c564d3d030b5d9b1fc0b169cb38a02949066b79f153e0b040809855affa1b22517f8e01224f2f4f50b472df3140c079e8a2e0ce7dd3d18e039fc9c847b4b38ea83140c47ffbf5b99068af7e061a36ffc17b45435bf002c0f7191489241906181b908166505f4dadc0ee54886ffe382854e080c97fc09fb48776e2c1010b62623fa2e33d74820119d5eed9db936c9bf015dcd54cf1d3c504e8203e93c59b23a6e233b038e0e5b2d47276204a9515e35486818ebf03bf7c1016efcacead58a07de3f6532ef3cbe6f4082c0cef705b6890300e480dea545665b7bdfaec0e52879cfa6f5ecb6fe2810c0085bf355c530bd033d2560e4c8c41a419cf9a01a42ad584d4201c3acf2402d4c86bfa66e7cdc8070be7fba5149b95efc0ef9abfadcafcd8810008b000141e3ef4f0c5a86a50e2c90159d01e36ef0e9c879e381160ea86c70ca2de43c500b5308ad534aca040832580e05616cbaca143f610c900c40c7ae143251130d2380ad3f2aba34bb608c731c0a43757e2ebe0d4b2a08016b5d9f9a95b0b765c500b883cb7cb6f274b9f807dfccbad8dd83cb1b0c068107d173b534751e80d37f890dd5f22dcec010905b6948c0871de8032d26ff4c1f9f071beb2c035e9997e031e4e35e810d153055d83b898f30c083b884e7aa7b7da530f9605d91f2b42234607ef53240c22be3163d7636b9e81f32a0682f09dbb62f94903a4942ec27623fd5d810008d00013df0e5f0f788d3e7a8f1c01e1c52134a8eca2303e4802bb4d55edc376aba7c72c03749feb2171d47b9c709602125c46a732d7269070cb00bac38da79ec8cd7e163819a933e0d93cbcfd79f4902e20e61e6f40102e6463809c8a3611b34c2a02191c03977bebd5ab44fa8b860655a4482d039fcd9f0407c6168fee74ada37601bbbc59f8e551669bf1400ce077e5794f690f18607ef1464eb1b7f19a8c3009f33914f6da7c2d08205d557aa9dff260446c30066e2900e806ff6738204c94c4a6ea65522e405e5c15b85a135e01bb9076d407ac836f0409397f20fcd707cf37e00ade8d5612f34fe1b3bcb0314f19ffdc153c5b81a251c7ffda85c04c1e92c03d06271e25d0b3316081e357b86868c64f09471c03c759b813929f75254a4818c15ddad1f74db63d014ac625b5d04a80f7a06d204b720044d9a2f408c45615bb9bf52b3dd8e00822f9d9270f8c1ef4080046800128000e8000880003800018000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22881766492) (instOfNatNat (nat_lit 22881766492))) (@OfNat.ofNat Nat (nat_lit 22888997628) (instOfNatNat (nat_lit 22888997628))) (@OfNat.ofNat Nat (nat_lit 125963473003236680177683516614680268348012111956765345412078464807417882133814569387034510527402184871942163624932993632224513616897156554276437329501989424114447685707345417668362305565327611296756843073700061653712065594972465918887790331279723273653579385355741904809257047225744425139614427458015021526128069747058551129065105167256275766641304876491511160489536851825455925458515985843929221117097803132879641018030651963467168452028490290207857255545113772499416385602305235495675250846801345281479874586066915464274481119469138814268761043144893895393483006489928830610185235350161309312372682752897063448708381406928183747162985032885096533926488051680790600721434605218593588336814853874223228211239507266834241661151161064273130123264057770071651343588647817303555320377171372025516899388896287155227100267177414582031770547562134132832523319485840546828350198132418724538263387888628838636062589006748907774870429029387824123501985314612718678606233159033033181306484604662811613612867799899227466011411357850383726317347199082610009072411291189896304321339578392804875121134650400978553657299496009204961044276682414083151225647238260490005733832311857615611123908777608138819046641208264780349564965014953379755666376278514285860290127465551521541651546431586956454406721228994435886071487760335372477804699012772251742167191910510349560324667286730607075497850997788372451053295567095320436785326896071725092382126068668933899367198361058038344929223754924800733617246872892396676736729282035452248416387535195702844910274485487102435824861217586300471155713774486888322323328869200817888249291860850112217269544390481471092657491640486524373463699082605704533364437059895912861270989703793417450751832896859244800736119836131141036960749376547087302923775109145341536240216094210158996398608742973735624337715680507118755503655318250975434489137587927452230550796330856286976683143435151142526676227858190311174099948784469644786700974532391266068437381702469892948695611619991033698262379074202278121279020474038559716483465917373941809921164761822258030193474563107959472571286292512420318858528751693568984588278588478546642089239191768876640801778752120399643879119204649422578100542434460574672760537900084362480301401550308561337837947043766516764966481120085141653042687324091787993579060577860105639452963662357797367811721162665728132870832608137439050468806469706283475310203891338696074396159144164240119153635442566381842598180408891128790641527443384484682121612560091713034170632040081926036151767465085721370526736643282814588970016881161966898264941845550809702684701750375418712446440087185940614077153143601464167041195315608489313160030275342092676958914712227171284790248786272207514331816270805291262994108637278679207165244836960954714944423578679128829201427479295661052540354200343596612707152609935403479143480805162884658490470098879991842938431347985084177746894569571565484368840529444599201848066461445478311089345691522551524598389298963448699509109317972183731680766582445908602793076093220352742318591665883730060481396741) (instOfNatNat (nat_lit 125963473003236680177683516614680268348012111956765345412078464807417882133814569387034510527402184871942163624932993632224513616897156554276437329501989424114447685707345417668362305565327611296756843073700061653712065594972465918887790331279723273653579385355741904809257047225744425139614427458015021526128069747058551129065105167256275766641304876491511160489536851825455925458515985843929221117097803132879641018030651963467168452028490290207857255545113772499416385602305235495675250846801345281479874586066915464274481119469138814268761043144893895393483006489928830610185235350161309312372682752897063448708381406928183747162985032885096533926488051680790600721434605218593588336814853874223228211239507266834241661151161064273130123264057770071651343588647817303555320377171372025516899388896287155227100267177414582031770547562134132832523319485840546828350198132418724538263387888628838636062589006748907774870429029387824123501985314612718678606233159033033181306484604662811613612867799899227466011411357850383726317347199082610009072411291189896304321339578392804875121134650400978553657299496009204961044276682414083151225647238260490005733832311857615611123908777608138819046641208264780349564965014953379755666376278514285860290127465551521541651546431586956454406721228994435886071487760335372477804699012772251742167191910510349560324667286730607075497850997788372451053295567095320436785326896071725092382126068668933899367198361058038344929223754924800733617246872892396676736729282035452248416387535195702844910274485487102435824861217586300471155713774486888322323328869200817888249291860850112217269544390481471092657491640486524373463699082605704533364437059895912861270989703793417450751832896859244800736119836131141036960749376547087302923775109145341536240216094210158996398608742973735624337715680507118755503655318250975434489137587927452230550796330856286976683143435151142526676227858190311174099948784469644786700974532391266068437381702469892948695611619991033698262379074202278121279020474038559716483465917373941809921164761822258030193474563107959472571286292512420318858528751693568984588278588478546642089239191768876640801778752120399643879119204649422578100542434460574672760537900084362480301401550308561337837947043766516764966481120085141653042687324091787993579060577860105639452963662357797367811721162665728132870832608137439050468806469706283475310203891338696074396159144164240119153635442566381842598180408891128790641527443384484682121612560091713034170632040081926036151767465085721370526736643282814588970016881161966898264941845550809702684701750375418712446440087185940614077153143601464167041195315608489313160030275342092676958914712227171284790248786272207514331816270805291262994108637278679207165244836960954714944423578679128829201427479295661052540354200343596612707152609935403479143480805162884658490470098879991842938431347985084177746894569571565484368840529444599201848066461445478311089345691522551524598389298963448699509109317972183731680766582445908602793076093220352742318591665883730060481396741)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece513_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece513_q852_oai
