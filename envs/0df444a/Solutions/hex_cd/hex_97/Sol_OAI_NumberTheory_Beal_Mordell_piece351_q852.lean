-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece351_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:40.630492+00:00
-- url     : https://prove2.me/submissions/d2562f22-d249-4dc9-b423-0889ec5a11cb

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
private theorem piece351_q852_oai : Chunk 11587574052 11592116452 :=
  certify 0x1cc30699870e44ea4386078c91d408e69fc97dc30204e4daf2c5f42d8d58a071868ff21dd2254529c703730243fed56cb9195a380e19bf300782b397e2ec9006d63282b94e3b805ab920348d4888f1eaaf728d5cb03391c55bcd4bcbae55a381000c900062d7d853f3ec2abcd17252c02eaa3c1d99675bfa6081e89761085a9103d5a24902b189ffddf6a16005d89207123c506aaac84a83f02986665d46b635790223814ba8e016e754d67a50c0c469dad0ef83df88d86045c15313d43d73c03f03667c47af22b8c52682920650b63b39ca4b1ee40fa7a8685eef1d9457e047f36950d5a283e63f0284d8bdf3d459daa32180d64012bee72d43000c5025f4eba7d60a555d7823807e6414dde313cd4974500298b3f192a3ae10f8201e99ded36c28895f84302a812f4379bf830612b92071a0c6f916eb96d13b9240d7a92c6fa31f84c832280f228e92d7eb7089f7812c0800a18003da6a4733ed3bc4887e2f668172a33e02c50d91424d72c09380d04a3d90efbc6424814fba9e2a3ba5ebcf5f1c0554805fefb2cf19f88606a6a976afb4c0e125c301425323e159873624592581da5c3a39b3628421793cd037a575e68f09021fb820502260288c0a860c7347039c446e23ee5ab8580c9206dd5221fff6269161040ac766a683b48df37c07960662269714b841ca26214b020029e001262606e77bde78294f0da580b6154b55e61366c40450352fe5411512765ff2d9204ed0d6cfbb52135b9164b034cdacf9a4d4b78fa820098172dae4e044e91040e273cb3fc91e78c2a08143abf0377370f09b891c0d892467337f13f9ad228144537912767cbb1164502d166370ae4dd9b41ba38176d86277d9bf9c8bd02bca9f12e4e8f66a1f8169ec46a696153ac3d01aef225ca72553f3c723815c81bd11bd0e58dc7fc9034a92cfa5a0a24341f80ddee447910ffdf92d71c0d5eeb9fc84099a775c4960489f2e0fe75e7d30c234b02002b600150edcb90640dac467326380d59ba7f056b593c6971c0c4c5e5b247495583538e0610ce7355762f803051408bdca5d4991f31fb7e077dbdc96dd56d0150c303880d88c7a4f5c0ba8202cff824fbcab2c0805c7030a211d6f0376513ea1806b1fe98fbaf804ab971c0374773b64fb1afb7dd648100167000bd41686a9a7728d751b1c4d002e372488a58bf5e96c920496dbb74b50a4bafa43030caacc319c8aba17b12581988bc5496f1e51f63612c0ceef92806ea9c0e6a06481903e4e292ed22e684b1c0bb22247c18fe98d5948e03ab9d457122ef2682c3018a6e819430481981881104b2b6919a2650c0d17425718be3522f4072681a86af3b4ba43c7e3d039f56afc5e1470171f816fcc3cc8c937cb5b10c098c88b35fccbb33628606e20f5c3dbef75b01040800b98007f7ffe77ffe080003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11587574052) (instOfNatNat (nat_lit 11587574052))) (@OfNat.ofNat Nat (nat_lit 11592116452) (instOfNatNat (nat_lit 11592116452))) (@OfNat.ofNat Nat (nat_lit 31371900946134768518566305435368796131180654384341932838073522759152691349902316758093281210128330183158747116583988602029955618124979825276563180843895196567950661153377433103336517282762369904618841553636418684551134728358352954333614272277735685709917987889267715401313431400250955776778594559536192693023723877612922358040960729276101261443703507756586379663656206309338910324905585668490489910476625138501405490050893678390209571011534543418949031510681598122164927390531078994697066690675490923143189302101459169869026987528638078073010317405882900607997628118499626602443893617433333669830132634292652081785453552924483674927943131203240099962867129658168914237364843909400927068787974737297785992248716282076621278734152821353449262809740260218001418880743809852507363473289264767784651397067106232273328458812719112201700944370506751493259295075772759042450558937905049450383527178443738988531915995280518963291258241766775553076249214295183070663286731952178071486095833760369142774388079128569007906353684061907851251626667156029589568662571074033551713209454583945497327454079704165161748713541384219037463941411619559320769355876550376436104319514045610979260323646290746147433437765761055336209928457895655898530937768919467391411484527150060959330702291432175164215654528447835843197191960621028211434562427753530055225954684899600783996286941140574703689262909726408388288718768099324809554725996280965420991710075673704558843161145588801689867608102705803248323687739487414515711381324971623636902758338545927287379390878063169211406138844230201660587910269201430978587840372914449583280475114164811639089791116727013285391278982536827096538632512244591263999280444290858827719171031077123914262165203197588942296262649985739276899004731302743543680919951427719314025450426451234890006940379039713708038108959428030200166030983188172994029689461744363549310741920123269668751899845521178683038674533653387911027467179650885101038647622253493404784725624787512768217068582718356698293750865329067873085882460673033125751368258133295449050554510772306434002034027515323431798475697400655231944159066312106411918787332739065683359942903842038774639182476687025817874866077735583379858986523899488162929972971370522880809179432493340577981165561492876281959627276777152380594776471517028437879891536116739066402020591739063990139491129988657589633482291087498365369040529514841676424275202858019739632828373960742613569324393223419908110402808471106355202) (instOfNatNat (nat_lit 31371900946134768518566305435368796131180654384341932838073522759152691349902316758093281210128330183158747116583988602029955618124979825276563180843895196567950661153377433103336517282762369904618841553636418684551134728358352954333614272277735685709917987889267715401313431400250955776778594559536192693023723877612922358040960729276101261443703507756586379663656206309338910324905585668490489910476625138501405490050893678390209571011534543418949031510681598122164927390531078994697066690675490923143189302101459169869026987528638078073010317405882900607997628118499626602443893617433333669830132634292652081785453552924483674927943131203240099962867129658168914237364843909400927068787974737297785992248716282076621278734152821353449262809740260218001418880743809852507363473289264767784651397067106232273328458812719112201700944370506751493259295075772759042450558937905049450383527178443738988531915995280518963291258241766775553076249214295183070663286731952178071486095833760369142774388079128569007906353684061907851251626667156029589568662571074033551713209454583945497327454079704165161748713541384219037463941411619559320769355876550376436104319514045610979260323646290746147433437765761055336209928457895655898530937768919467391411484527150060959330702291432175164215654528447835843197191960621028211434562427753530055225954684899600783996286941140574703689262909726408388288718768099324809554725996280965420991710075673704558843161145588801689867608102705803248323687739487414515711381324971623636902758338545927287379390878063169211406138844230201660587910269201430978587840372914449583280475114164811639089791116727013285391278982536827096538632512244591263999280444290858827719171031077123914262165203197588942296262649985739276899004731302743543680919951427719314025450426451234890006940379039713708038108959428030200166030983188172994029689461744363549310741920123269668751899845521178683038674533653387911027467179650885101038647622253493404784725624787512768217068582718356698293750865329067873085882460673033125751368258133295449050554510772306434002034027515323431798475697400655231944159066312106411918787332739065683359942903842038774639182476687025817874866077735583379858986523899488162929972971370522880809179432493340577981165561492876281959627276777152380594776471517028437879891536116739066402020591739063990139491129988657589633482291087498365369040529514841676424275202858019739632828373960742613569324393223419908110402808471106355202)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece351_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece351_q852_oai
