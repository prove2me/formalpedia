-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece523_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:19.36307+00:00
-- url     : https://prove2.me/submissions/561cb00e-2053-4e3d-b730-46749945af54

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
private theorem piece523_q852_oai : Chunk 23133124584 23138656496 :=
  certify 0x3023a60ff8e0d3263d008966378a064a0a5333920697a826568fdccf06f7240119a2da6356e3dd3b860744608e5dd42abfb8c302e2dc7889ddee105f2181d2a0cb79d7eb06c79c5034dd1060f829aedcd28a067825942ea1e2b2b84303baf7dfcef9f75b9e82066adb9daa30447766f19340ecd0730bdcee818c7e03245237925da3dc3ca8cb03428fa1763a575111f8017fd15926d1c81ccfc0cafbd222d2d570f9e815a4016dad7f682df10c0c0e45e22a1cb41ed78603633feb1ee5e1d8d50401fe3d3ae57577f1de8606afa4df9acd4f47c8430315401218c8bf05b096381cc11eb9dc685854bf450085bafdb8cf4627023238185e46be6d5686a76945030d30864d6066a912789206a7b5585eecb49c1c43006284b35a6ad0cb3a820585a13c75ac5c4bf5d140c346d72e40399b9e6081669104bd3063ce3c231c02df6643b793636112a648076db0d35a2e6c453d01f5a519d6f126aff0269200703795840b25fbb1040e0435dc8961e4989568e064cf0a209b904ab43f00b63080b18a85434668a07216774069657aa1e4c701b4942f806a218f94b23819e941693138fac61eb4902000b5fff8b523c9a9dc2b07d444165801a332b3a4caf4ab90089297b63ce626bca22380511c2891ccffd45cc10312dfbf35c02c2eca08a0745e25891ac2469bb01c22e4d0690111f81f817d454de19322ccc0ccfa3af5c765d33e56280f0b69a18c86181a950c0eef97dd9c36a1a9d3e2805ff8c79dfa3f8c546c5035b62effe54dfb8630238077811cb5f7e6b0b21dc9032cb99f48b815d04df813c5f7d8b31bafc28fc03805878a95df83995ce480e3f7cda0674e9651745033b3030dfac3fcae9f8022b9f47613d4b35b1dc902000d9fff83e7d032efc75074828203cb34e2e2168f4f7b28cb0075568017fcfe628872381a38a50bd4b21780914503a1c23df92ab795b150920732bc8267fd4ed5394301664ad42b4f3c8845f81aa3035c212f63c5ebe49020a8a80b6c33cb2f948a00eaab741cb2282a53f0270d49c8aa33b6b226181d8f545f08704635038cd405b788b9f4f7218047c959c20fcfd454fc0c064efff4bbfd08f4e2807e2b5c89d5f60e984103401c33059b9ba33628a018393591a19bfbb0f40d65f0f8a71b96eed1e8e02ac9a4ae1097881bec303c44598e4c65ca90a623819084fd0591ff36db60490081d08116a26575f078a011e123b6b10e1d59ecc7005fd1445e44a220786181e5507999fc81563902de10deedf8af452fc59203cb33da1763ff4d16bd2403957ef6ea9ecc5f5f72481734148dd99d545dd4100e71bb14b104a70e116258071998ff078b2b0814c501ecc7879af558f2f08f92062a5b0407de3357a5d3240304a420b7c2d9cff0ba48045b0990e3b16b313e172c008151d0511d7cb0cf68e02dddb1c07352e58dc0acb0389c9bc24162fd571f81443e5d3bfdacf912f1d2c03047872757f8768c888e060df2d9cbff4fbaeb4300f94d7f898282145fc8a066b02c67c411d280b29240b02ee30e3a009b8917f9600668f5d8b3616821f7c703c8aff9f89e59f0d988a04001bbffef60c0c3ece07f488ffb0cb030fb0a87810ca1a3990e5803fa5a71a49959023845009f0f4a0b965d2284a18189f356cd2e50f3acb0c080039800187fff47ffef80005800038000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23133124584) (instOfNatNat (nat_lit 23133124584))) (@OfNat.ofNat Nat (nat_lit 23138656496) (instOfNatNat (nat_lit 23138656496))) (@OfNat.ofNat Nat (nat_lit 5675155782497719261917268042695349252827322106537541462323598382719326896148610825186506293548315284514706966664763918597295115667662226924169441072388194951061256710519410964705484773220093666005701057220146352538973038433763286623449159685945764566885993349287507746965595819898963373442206962958612929761829332806626144250799325087353276763096661534029568592368614524455602721768241268290551837602939673858693039545470504371765698547470842584596238344926958434212967682906615569783959871610925123679633998839979183356646992810668852025269918782106366286773571125546239291259068230578845721699096486035450233399176260529620735495458020729381328077295164103493057513965956512483330716949991764538506165120325103401546741804981583037324174393416269797749068676540219440005430182116766136375252805018042871265326557697414973420518012520982914329277195016888378189441720903810642156741625546761182357853280866247634845071407041006614539872932668212206412321598001840513256519818674728077588124004481659945396837745197657983654815685783542124784556019830800646919327232406159947829958286763529355237412187468566447255087785133022724536498530455818924243850143057253274760022614829622709392264757633750940504010102858521650358992332184263550801279002426122023307028559045397334133716162935200026231547874649800922490736201715871703519988459255486643355973075560959412392614443019614873892099236615086342505397299525748344949886480400071082331543670344540044815452523520066446159867587224856720784475375439510197351384718918607186364607293487241105984330914705877145511109089716120678447220114229030311342576086669196324509546165504221960474352466569853115317114741007504628236767450038272543472881207510435519197567359541705212716489472899441884017330782437991677956882743301183563372406151018380922056282644163526228453337027291871550929389025721509612142244332013652303988414113108108961314362910908076361673535843038451143056470043710216785344105418033499130493962718249204025880075322733814772657833552757776453321899946175441562187097584043694644795437806000004558959794369301942156795472053813375634812266580691428607355808841401104999390738604650289788593048834490516649059573392322140893007178334054497311595557002517979814360571353304168584354285553696684614028227588695890697551101582772396591173542582380488887536626822681684030461379610119070571385916753179188158602509144722098014182619885365489619495412763234884351173219834382087924116672843279576570058035961130306326259999037417671994736832196548749767900732947328841078569673103524027426709153725357366446440719543679176536800045533232981069748332901246920464793187093081662151812807133548635504999435203875544231719399990821773885755151865110796915354999447847101012438753560001406227853880564491401387536357285745545411838547713077199602502627367450265473080632045497910949710867041173838630467147097461139551038196940805) (instOfNatNat (nat_lit 5675155782497719261917268042695349252827322106537541462323598382719326896148610825186506293548315284514706966664763918597295115667662226924169441072388194951061256710519410964705484773220093666005701057220146352538973038433763286623449159685945764566885993349287507746965595819898963373442206962958612929761829332806626144250799325087353276763096661534029568592368614524455602721768241268290551837602939673858693039545470504371765698547470842584596238344926958434212967682906615569783959871610925123679633998839979183356646992810668852025269918782106366286773571125546239291259068230578845721699096486035450233399176260529620735495458020729381328077295164103493057513965956512483330716949991764538506165120325103401546741804981583037324174393416269797749068676540219440005430182116766136375252805018042871265326557697414973420518012520982914329277195016888378189441720903810642156741625546761182357853280866247634845071407041006614539872932668212206412321598001840513256519818674728077588124004481659945396837745197657983654815685783542124784556019830800646919327232406159947829958286763529355237412187468566447255087785133022724536498530455818924243850143057253274760022614829622709392264757633750940504010102858521650358992332184263550801279002426122023307028559045397334133716162935200026231547874649800922490736201715871703519988459255486643355973075560959412392614443019614873892099236615086342505397299525748344949886480400071082331543670344540044815452523520066446159867587224856720784475375439510197351384718918607186364607293487241105984330914705877145511109089716120678447220114229030311342576086669196324509546165504221960474352466569853115317114741007504628236767450038272543472881207510435519197567359541705212716489472899441884017330782437991677956882743301183563372406151018380922056282644163526228453337027291871550929389025721509612142244332013652303988414113108108961314362910908076361673535843038451143056470043710216785344105418033499130493962718249204025880075322733814772657833552757776453321899946175441562187097584043694644795437806000004558959794369301942156795472053813375634812266580691428607355808841401104999390738604650289788593048834490516649059573392322140893007178334054497311595557002517979814360571353304168584354285553696684614028227588695890697551101582772396591173542582380488887536626822681684030461379610119070571385916753179188158602509144722098014182619885365489619495412763234884351173219834382087924116672843279576570058035961130306326259999037417671994736832196548749767900732947328841078569673103524027426709153725357366446440719543679176536800045533232981069748332901246920464793187093081662151812807133548635504999435203875544231719399990821773885755151865110796915354999447847101012438753560001406227853880564491401387536357285745545411838547713077199602502627367450265473080632045497910949710867041173838630467147097461139551038196940805)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece523_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece523_q852_oai
