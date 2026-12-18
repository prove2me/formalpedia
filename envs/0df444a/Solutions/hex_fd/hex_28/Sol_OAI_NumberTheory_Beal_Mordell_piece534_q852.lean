-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece534_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:56.352509+00:00
-- url     : https://prove2.me/submissions/c69066a3-dbe9-45e4-8851-1d7e2af6d3be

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
private theorem piece534_q852_oai : Chunk 23192634560 23267783077 :=
  certify 0x6000ae0007eefd8c4e0db13a6c34d9207f94abf80a02f7b5a0f24059e9061159a9e8ace081bd939e1f616a8799ccc90323d2242a969971a6de3816cdd3da9163b21139b72c047cf8b597a73f522a6d9600709036ebab60d6ca5324080047800248004b80029e2f3afbe19ddfa42c88e065f5e54ec440a97dd10f340ecfec7e609a3d9d86e2480aae3e31189959377cac90370c08b1e300612b0309206f162772a68edaf6043cb02c16da1837f25027f82053abe62e8b184e5c82b2408004e8002f8005280034c6595310dc635a01a606680d40d8aef6e4cce6b42c9038180665dd49160c5be20e0c9020015a000e60016a000fb7d33ad9e8054aafaa26581a0c08005e800438006280049b46e810e8d1c7648be56681000cd0009cfffd4fffbf000970009500093000910008f0008d0008b00089000870008500083000810007f0007d0007b00079000770007500073000710006f0006d0006b00069000670006500063000610005f0005d0005b00059000570005500053000511285c636a249a9c41edcd01a7813391243d678bb2f9a040016400131a6a034b912677a1ae1134035f05d9f4d39812a8169605c47097afe5eef496b92407505d78b6f2298641da96035b09b372f09fbf83644b03951d61e3b2ea473543a581a1e3096d7b2b4e5da14901bd842a57d814f88d6181b134187138761bcf8932c08003f8002452d28523b6b730fbcbd9607ec39143f0debad9c430100f18ee66e7085a6e7e5814b67c70a4d3bdcad3412c01ed027315bf4017dbfe48042ed713d81102a647772c0633c9d8f0e556dbbb4c9600ad253b50556839fe18cb014c4d5ad1fd5725f2f2a581530f43305cc886573b12c022c0eb19131bdae10a8e064786f27a41e0138143017ded598873906c29829202f97ca381f22ad2a4a44b00d4048bc63447e2aea5a5806ad95d936470db4bb0c02d1cc8283abc53c8128e01e13c50d490e93dbcc0cb018ec0d77ebebe80c7a01ebe608a05656878eb524080046800223946edd1a20f58082e626806b8a3c64a473a26bb30cd02978952e2c00051e6b8a055b61fac921a2a4e93724055ff537d9ead7fd25fa9600415a31cfc429461d3140d5666c47e8131fd8042481c70942c7414974b1045021b265427a511063cf6380511fc0d8be9c08fe6f1c0dc53136e5e0125cace2807b6bf09e11d2db7bd00943e2d11c68816d288a0400254001016f7775ab8f8a1e3e57cb00f948b6dba1544384089202ed98257bda9158b611401d8e71489c3244d2c7b96015711eb4d59dc6ef4d1402aff577b17bb7fee2c8e01b0c7e1cb20cf21794300a23c335bb41e9e548825802210c2575797c4897f1c0351d938958d68285a86025ab9f3b6bc30064e0f2403eda323ce089bd8da080eac00d96dda49b4bd029fab36a0f53dd306e1806e5667ef3ccceb547d1c0a028f9e335b9c1e22e2805ce887dc1db8bc08004d80032800288001080006800038000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23192634560) (instOfNatNat (nat_lit 23192634560))) (@OfNat.ofNat Nat (nat_lit 23267783077) (instOfNatNat (nat_lit 23267783077))) (@OfNat.ofNat Nat (nat_lit 960652233958990699470151123290833822536845679599694478765306471086669149882674320263357063648817148965203440699347334802895229629427255991935382172905140604440723102805067024354748372316010771170884502184084075620698023754970648337540816771001593779911196068397232660031566635861488945990876428869673459634254486499332927445049719696079889199158537487421345903493753775458231148004287897674751342423062614943260379486787678717124573545752127399771059533107987802658890514217329636683367580349169372271952211049884846440762759942530380997818975384209035281893135630238922694287709111233442389369355126289996908660044973659924860449734805915617101988003684755203606036214097378364015393649835889750091608851352631534701723792380685513359909699759277253873168538101694335575391265091172857427232271119208054976472730402624924722511573640888416242655573650744443591330630852061560317835933363125793978263219723847401350336233179720285486121671509161845324352302235533892851665518748813321796985295251590936275820510368075600887699016549805613202475844952292349657605974820170413875237163591603819010441917444576901470376065705910420618542271490818533887883002152136357384092836627709585072985979354657938971888950426663387480978546726117323534099538811073555349813406246196366778608286143039298332268798781820448150275763338786780789769965102057445962517656451955149882017352409805659723982767317962331070193812069463522231172010942953080386843303864649092614641257032309458337063167492007512421010980587979195787468140818459884120992796701441458366682735924687485816593089112269185404072328473655257620801136617191650215208311762261501937912913664726559662952694209702231332850195691548317426018083960426916258023616647828459409321045221940592174018382260269060509433629142618892953811231839911694312376906776828063602883632552826764352709532963798523562251558789642102649274931135058664206799094915517591361775290115013330355972439549969690374984542800126413490614155734626643445713157960549129485833024559613691060173044303698727447331032775864618848646180014025782128925428654738636785483985774135561173230172687910994669040279249257332573828491144612316495431673516629660220320791966665229225938810428981762981263124997268406752872121781754834731904077210675220578759126147691991096306628134333371285744999304721265726463411893019986533602346219363083741185754857297776746575919871563169685385115805872533744073793445212074150661714929073328973413366050548777061086936475114300656488203797694174040709709555273792625041436085412518354356749688389120623514030668966172033029) (instOfNatNat (nat_lit 960652233958990699470151123290833822536845679599694478765306471086669149882674320263357063648817148965203440699347334802895229629427255991935382172905140604440723102805067024354748372316010771170884502184084075620698023754970648337540816771001593779911196068397232660031566635861488945990876428869673459634254486499332927445049719696079889199158537487421345903493753775458231148004287897674751342423062614943260379486787678717124573545752127399771059533107987802658890514217329636683367580349169372271952211049884846440762759942530380997818975384209035281893135630238922694287709111233442389369355126289996908660044973659924860449734805915617101988003684755203606036214097378364015393649835889750091608851352631534701723792380685513359909699759277253873168538101694335575391265091172857427232271119208054976472730402624924722511573640888416242655573650744443591330630852061560317835933363125793978263219723847401350336233179720285486121671509161845324352302235533892851665518748813321796985295251590936275820510368075600887699016549805613202475844952292349657605974820170413875237163591603819010441917444576901470376065705910420618542271490818533887883002152136357384092836627709585072985979354657938971888950426663387480978546726117323534099538811073555349813406246196366778608286143039298332268798781820448150275763338786780789769965102057445962517656451955149882017352409805659723982767317962331070193812069463522231172010942953080386843303864649092614641257032309458337063167492007512421010980587979195787468140818459884120992796701441458366682735924687485816593089112269185404072328473655257620801136617191650215208311762261501937912913664726559662952694209702231332850195691548317426018083960426916258023616647828459409321045221940592174018382260269060509433629142618892953811231839911694312376906776828063602883632552826764352709532963798523562251558789642102649274931135058664206799094915517591361775290115013330355972439549969690374984542800126413490614155734626643445713157960549129485833024559613691060173044303698727447331032775864618848646180014025782128925428654738636785483985774135561173230172687910994669040279249257332573828491144612316495431673516629660220320791966665229225938810428981762981263124997268406752872121781754834731904077210675220578759126147691991096306628134333371285744999304721265726463411893019986533602346219363083741185754857297776746575919871563169685385115805872533744073793445212074150661714929073328973413366050548777061086936475114300656488203797694174040709709555273792625041436085412518354356749688389120623514030668966172033029)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece534_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece534_q852_oai
