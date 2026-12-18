-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece727_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:50:32.796487+00:00
-- url     : https://prove2.me/submissions/fa6995a6-ba00-4ffa-9640-cac1d4546d20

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
private theorem piece727_q852_oai : Chunk 45651207604 45687198484 :=
  certify 0x16504729bcbcf4bb260801fa6d26141e21b10c102159ac5a339d81997a4a58031f0846a79da01bcfc06ccbf3ce9f778b55de64806ed0d6b2be7b5c16fc02af710539282bf907e0633aab674750a94e402018cee3a16815dc60810002f0000d0004b0000b97d69e4637aceb801b490300ffd1b15611b6a0793442451d3218253047031ed2ed6dd585c7bd8e380c76c0be2fe8b49c8f0c0c564ff2ee757f260de28072c8552ccce94443d036c1306273bdfe22c618190a511819437075a50c0040552e7e98f0327600707c734978dc904309cb000b81c966c19d065d08a0101a45dd1088cda0f40034f29dfbfbeec45e805260fe09a6e0c7eec02fb734a58c53409397a480625b4de966c228cec025eef24a72eb135c80287d4c4d7a2b26389f0f775c03d014b351f064da7f000490000900049000064b8bf0afafb6dc8f36d2c0fadb01308f72c035b8248022f5244cd37cc0eeed49032977c4fae2b228a35c9200d04edfb8af6176f92c701b1a8195edc49f20b38a0112236f0337b07554c300ab47cb8662c55ad78207ab71fd52527005c0219767fffa45d806349b82f6369e833d004785171c428e7e596e3815b8b134bdc0520c8fc034b039e3445d52a558e404cb6021964d3e9f70158e3fa045247461d64bc568601d4e02b4dfaa443b5060775701a8d1df16636977b00047000050004500003fed5fe6d8efb68dc10c0af114deacb2374bfa0804819bdb96c8cdb1b091c09502bc3dfbee8821898e01e84374cbe36e32f1dd2402f7b51eeec05c57b706480691d30ebb887ca7f4f1c00065ec265968069498600e6f7b8f1007a97e3f140d8f3aea3c0d00701a081a3dff6d2935fbba030c074b4c65ca1e69c1c81ee73fdc55b8a52b3d035fa293cea234f96258a006ff4733aa78abba64303a4909db9c3460c7201f5d7f1fc71dbc9cbf00f8c9e448636661a3e6920018ddf4c59ca20ce402c2385ebc1ee7ed4b8600eda29d5cbf5f2e18042323640611797800a5d67e78f75c9d10be8505144900e91bd54ca7e2a5e1f804b2c5510d8b7d20a52a514c0b79ad13966ff786dec0010c0000400103ffff87c1ea1dd700e15a5d7240c52129d6ecab79a87b64807aab877abd6501097f1c0e747ec3fa3a4d8f87e0535d47197c48bbca9d1400ce2ffb857146591c860175a4c2d3973019f3430309e324906f9a56a017120a56fb284a4e40df36f707124d1a097e03e3eaa6bcda0c97bbf00c86f3281f46706f548a5819e5c8203ea2a10c9511c097c8868678ffe3b7d8601679015c1934966e408001f7fffe8001e7fffdfb636bfac88125a54860063e18626a389ab8cbc700cb4447bbb22d021e329201efdcd307e68aff5a83240245c23986309454f7e2801aff7dc116e12cc0cdbbce4e479c82f9e8017b5e5de8037239efc08001d80010800087fffc80005800038000d8000b (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 45651207604) (instOfNatNat (nat_lit 45651207604))) (@OfNat.ofNat Nat (nat_lit 45687198484) (instOfNatNat (nat_lit 45687198484))) (@OfNat.ofNat Nat (nat_lit 114935326927202289154517488536309128091243695991344546036035013252157080987384317798286530700213226067522733151082801248187588309051243426630867734397974108708385285365481090352930762990320088072824613447610201581782302431849338121750052165323751813618987171930219549345341882981610086456560305743972402684872619953751925493932546525012712297773356433455870996835276114552251708173343041716060148925520953551290640400691122610938898987966425871535382456008979001957706629540703126047427516244753301072594873372613601596011445915620571757401401000114996910199878996810997165717427681829750636771318301009197750075220658880276029174981587873567958168680574645141321251807828985876885794688520833404047342017272757310249851697571775258382877859949772247540829473409305340892956920076052211860027743386739551766505828533906445290137017124051459345098837034962918644150845233403657835156740429156362451234593923620496657822869957192316764546258356333984147195208878027624016793737147678648703413909823066503103084174300426192237171323732803376303586310450128540881651854533590161763877235323831376928631403423263099721343183358070782106684364175512604377906896574599905337384000342536397850996455517844415008707115135265735964868909005373276526493319981035084588562446859883119303666317436211295240314334058614042672828890983124587401170681971437720349168171621202907837878352104587466379769794828997229747035380083089241710605624397721994683900118833988551746947361248701709567372347098429192085461106780650040868699848151987315954827530716406565017933736017409969017870375072321764591068291439986306924504594196061741881108373773297761930604985108107998791387144238393259999548398436190522431091826667416249697667448250191286842941014421383272240072909105151733839684764602112367256858114301668957549366799695651423964697601739295340620823026404956198736560123173866982886355156491144065492332023773740814579408474275687113541939158537971544834597864661821121509383339081765739452239696353100100064465508619868947326021493106781875257783386489378700233046247772785507946516319033750219906737277477968070115373125719745748416471804259803717281698513971652762772495432684824365448850222226073544870652328725522553134427632780970286654070106204164246025992056409410640390199356497363223495535670781304662722172131776566770191513185439493031966380734947419735297184339412085455163211823239807679474903919665466575286651946679695268056922865218905494731464044281488796590015287860352119539267797003) (instOfNatNat (nat_lit 114935326927202289154517488536309128091243695991344546036035013252157080987384317798286530700213226067522733151082801248187588309051243426630867734397974108708385285365481090352930762990320088072824613447610201581782302431849338121750052165323751813618987171930219549345341882981610086456560305743972402684872619953751925493932546525012712297773356433455870996835276114552251708173343041716060148925520953551290640400691122610938898987966425871535382456008979001957706629540703126047427516244753301072594873372613601596011445915620571757401401000114996910199878996810997165717427681829750636771318301009197750075220658880276029174981587873567958168680574645141321251807828985876885794688520833404047342017272757310249851697571775258382877859949772247540829473409305340892956920076052211860027743386739551766505828533906445290137017124051459345098837034962918644150845233403657835156740429156362451234593923620496657822869957192316764546258356333984147195208878027624016793737147678648703413909823066503103084174300426192237171323732803376303586310450128540881651854533590161763877235323831376928631403423263099721343183358070782106684364175512604377906896574599905337384000342536397850996455517844415008707115135265735964868909005373276526493319981035084588562446859883119303666317436211295240314334058614042672828890983124587401170681971437720349168171621202907837878352104587466379769794828997229747035380083089241710605624397721994683900118833988551746947361248701709567372347098429192085461106780650040868699848151987315954827530716406565017933736017409969017870375072321764591068291439986306924504594196061741881108373773297761930604985108107998791387144238393259999548398436190522431091826667416249697667448250191286842941014421383272240072909105151733839684764602112367256858114301668957549366799695651423964697601739295340620823026404956198736560123173866982886355156491144065492332023773740814579408474275687113541939158537971544834597864661821121509383339081765739452239696353100100064465508619868947326021493106781875257783386489378700233046247772785507946516319033750219906737277477968070115373125719745748416471804259803717281698513971652762772495432684824365448850222226073544870652328725522553134427632780970286654070106204164246025992056409410640390199356497363223495535670781304662722172131776566770191513185439493031966380734947419735297184339412085455163211823239807679474903919665466575286651946679695268056922865218905494731464044281488796590015287860352119539267797003)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece727_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece727_q852_oai
