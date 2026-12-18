-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece540_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:44:04.029614+00:00
-- url     : https://prove2.me/submissions/4655c40d-4b06-4adf-9492-80e707d54120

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
private theorem piece540_q852_oai : Chunk 23316450412 23320124816 :=
  certify 0xcb7641d1ed4f94e5f7c70397eac5f74c82aff9f80c31bdfa5f597610ac450340f56856a19c075df807bead404ede55be190c0b641ee053e2dfadc80310deff42cc97bdbd00f4b9d02597b93cf8e1805250ffe623050d5dc101174738f4ef4ab75048a00a3ffdc5c7476e373f0298185092d98016c080e58031d4f6db406f9946fc03949c73b367ac0eb8679603db9107db8aae025b3140abb52f9b2a26d12de81cd57f3feab65390dc6c9021ef60bf6cc9e1697a06fa68292b40f8dfbb0188456061ed9294bc18a02d5588994633d92bb00de37ecb7b29edcb682014dfa73a8e0d900b7cbb0ad701e402a21d532b1771fefb4f7a5b49fd8f2a43018180c0c0cdf1cfdd1887bb97eaf9606fbf881b7d94788ebf0180cfd4989acb665147a5802f16a37a0f93315e5abf3c05e01b8f863fa6b6dd9f87bc656f0d3affaa32401d9d2caf3c36c6ae3f5b02a8096acccecae812cb9a8c458abfbfa807a7a281ca9a20b9ae8b008ec013a0170205b104ee7c26ba600ce68516395d1b2e0f0e8ea88c48a71c168a013f7987daeb4da6c5e6050d700cddb7bc68e8c8edd7c6f33ff5a8dfeb21bb494d032898d8c8d43576da82728efcb1c0372dc52c002e01f072806f3e87e07637cd21966888b70050051479a3b91e40fa396981b04e0a0fe078bb625c0b3576d0cda5a9a2804c855dde683ad42ec0215861450ee5e5ad98980a601b8ad82a10fe032dc6d9fe512d08cd07cd8a005c73f328e1aabc97eafde22034a83db879a06684fb2a3c97d363b0014aa3ebf4ef2a0c20c967801b40490247c8b0e019b2ecb4ba7e6731f807eb15e781402f40632d04ff6c01b7f12f3e8cdd3dc7873d3495b6cce4126e71c0e9d76d138d25d0006d000110008d0000ad5c2627e76febdd16332c0fff9b4d786a3fc4938606f2e3ff12c0ff937926cb0325644016edf86af7a03b0245a80d976945112cb01296f14134f5e5c10d8a02e2b44c6a27736e4f04066311530559834fc3ce481b96b96b2053bb645c101bb94d326c76b62786180ece464cfa3a05d016c503124dcde9b129ff14c6381a522038d247c0c04f0c065369dd4a8a722eccf8e03b6b78681488cc48f7c70088a212ad5d2a0db80a295f64aa60377b85c5033204547e48a82dfa6180a166c30cacb098485c5037a0bd1cf3af2297204e3d2b674f409426bf034bdf5ce8a688a21df8072f1ea9d28ab4f25f0c08d93925a3bde90176003af69c41c450cbc6a4cb030489640fb7576204aec49c41a820722b432403bc6824842b54da801fb0b8ebb4efee24fbb2c07357d845b77f991de81ef5506cccea80f02131c00a7c544a36a5a93b7e0057c2ed4c5cbb9b7008c29e3ad2bf2f280f8a000adc0a92400ce6e4022ded4e86245496e03bdfdfc0a60d6d8f70401162f92dffbc7b6e052801a1b5ad96098dc300ed6b15c53adc0e33820007bed517d0089b6f8aabd9d43418afa4598a01e36302b58f4c948dc5dbed70205dff3ae35ac15b7bde597a51151e3bddf0c006d6db9a4a3928250e281a315c9883063739bd00a36a437103b0225da05bb6b8171e97a3fea2acf36f6e5bdf33045fd498a01c2d24d51d302a1bb02388f55d3d92f70870d920143dc22966abbe5cdb19ff540f98cee8138055dd06e79f3250fb210843c700a01155b946b6d207d8f0698074465aa53a47b0e77ef62799c93162951192004f3b65f2258349c1f14005c535a71947ab6e016dec8e68da9f507ff79b4402df965e4d82d66ac0c06060303018180c0b7380a05ec39b9b5d64d996000634d763018484af4034ce90752f52643495ed8ea805bcaa3930328cb4e807585727bbdb77260da67818c59574f769b35f5a61675b0d0d863e280171cf6f0b27564aec035e61436cd1b066dae266807250796f2caa6cba8004480009800078000380006800048000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23316450412) (instOfNatNat (nat_lit 23316450412))) (@OfNat.ofNat Nat (nat_lit 23320124816) (instOfNatNat (nat_lit 23320124816))) (@OfNat.ofNat Nat (nat_lit 47822834707076625029917482208895068538555432495118420399223910520201895570745162391879914271821340255151733211910587351676998397459979094504144992542851650702833572479690941997449201273825952566661655818140418348113384586550754055460196947703308844212941150241607535815378153900334632398053030019400388474937331278719770048477364672220745606715634629707944148845285764131266739284586044230045236184600605535295556876812222417325992330552167504039979763106174308415802054114941656015295550526099669445215740082241537560726312608718640610166454953191402302194000760116049868525808126616873987021977263503501591609026945208603923513384817114008647381137463489178323032026991855116921304501709827650886421108690415276766199460929769841867008134356353711976277458077107926304483069842479512288194376343104509899213119153991693760939920421373363771430524769017348634931047109091866257248774627680600232419307960938691770820136823032490482317330555412566083179321707397537291170763005547717518741125032592359160922511680908721340934552451508958442718034473060704040045150219095608901345847888785191789996197936564264657764875313090979850202551082929379928486737904330812448700341277681979959047335670709477016439654280674213503849335132491261055255073231734542200979855824164627302424357550327087189426823370430171393030256614570015131892752008791950830015568117782170091840543180000069109910856662773549612562785700784206539816097669401511641994680556202687776376522459076168567009379561830915884718009846256481571050056233291478271539098747573106620828727644628808754289857846792231283096031245416263087050415638602923628719128248423600092152587882790781305211808058340558417778741551871514667553659865278152193781108421427959920199438266376282768018141039487669024228869383691015672133019522013915268441695874660300592912966800251717586521856362579274756523323129706848804346662343168272365866324670438063886337644708644514990502212535486179445024487784322678683606597728727354365097715943839885975819701858437370691833725158786796492639165291359502766317344197646200429013390795782186676775297883527281446651901002317741301904661437192035610156822101017422375347361783056003902478065908496133983853094510994780445424708789161099962878389787459602460615238381465338559674374738642656446314372404414778881077857109793612907917350656192939663162738346309878068758261036170915113652812817296469724068102939322264824589515012787610780380085407109268260639543119155612688827012772576047490063273355935831943481279632830174057677791445834743390194157133674498993814883737632874922252547478669053790549439661908631163783408997403823737658274523811659014941099950283404203292105723489366042157544929017636975577909441704225608121107667935235556170678480165512702645580095555690533162572548132177227158918916204680533931339888358174006132465283220359540055756722047122661434393129347043734316364943694428756057124064356763443475474851794679085051699643571279369459745550921347278911497526389223768793160881876953140137866362045379462022678599001552929555015536944883274074188631121839335999240900592760588935007760832017904546576721405593919222098044819191293258856890515930011443630647350690386025177888752833644564287246868030905972714484780897714746365893249677223851353009430207239641989163136405105103959737899847205041086032275570693) (instOfNatNat (nat_lit 47822834707076625029917482208895068538555432495118420399223910520201895570745162391879914271821340255151733211910587351676998397459979094504144992542851650702833572479690941997449201273825952566661655818140418348113384586550754055460196947703308844212941150241607535815378153900334632398053030019400388474937331278719770048477364672220745606715634629707944148845285764131266739284586044230045236184600605535295556876812222417325992330552167504039979763106174308415802054114941656015295550526099669445215740082241537560726312608718640610166454953191402302194000760116049868525808126616873987021977263503501591609026945208603923513384817114008647381137463489178323032026991855116921304501709827650886421108690415276766199460929769841867008134356353711976277458077107926304483069842479512288194376343104509899213119153991693760939920421373363771430524769017348634931047109091866257248774627680600232419307960938691770820136823032490482317330555412566083179321707397537291170763005547717518741125032592359160922511680908721340934552451508958442718034473060704040045150219095608901345847888785191789996197936564264657764875313090979850202551082929379928486737904330812448700341277681979959047335670709477016439654280674213503849335132491261055255073231734542200979855824164627302424357550327087189426823370430171393030256614570015131892752008791950830015568117782170091840543180000069109910856662773549612562785700784206539816097669401511641994680556202687776376522459076168567009379561830915884718009846256481571050056233291478271539098747573106620828727644628808754289857846792231283096031245416263087050415638602923628719128248423600092152587882790781305211808058340558417778741551871514667553659865278152193781108421427959920199438266376282768018141039487669024228869383691015672133019522013915268441695874660300592912966800251717586521856362579274756523323129706848804346662343168272365866324670438063886337644708644514990502212535486179445024487784322678683606597728727354365097715943839885975819701858437370691833725158786796492639165291359502766317344197646200429013390795782186676775297883527281446651901002317741301904661437192035610156822101017422375347361783056003902478065908496133983853094510994780445424708789161099962878389787459602460615238381465338559674374738642656446314372404414778881077857109793612907917350656192939663162738346309878068758261036170915113652812817296469724068102939322264824589515012787610780380085407109268260639543119155612688827012772576047490063273355935831943481279632830174057677791445834743390194157133674498993814883737632874922252547478669053790549439661908631163783408997403823737658274523811659014941099950283404203292105723489366042157544929017636975577909441704225608121107667935235556170678480165512702645580095555690533162572548132177227158918916204680533931339888358174006132465283220359540055756722047122661434393129347043734316364943694428756057124064356763443475474851794679085051699643571279369459745550921347278911497526389223768793160881876953140137866362045379462022678599001552929555015536944883274074188631121839335999240900592760588935007760832017904546576721405593919222098044819191293258856890515930011443630647350690386025177888752833644564287246868030905972714484780897714746365893249677223851353009430207239641989163136405105103959737899847205041086032275570693)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece540_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece540_q852_oai
