-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece526_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:23.438496+00:00
-- url     : https://prove2.me/submissions/72be5b42-17ed-41b0-b8f2-15210eacb00d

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
private theorem piece526_q852_oai : Chunk 23151221460 23156573664 :=
  certify 0x1edd61ff3c13d105ba080e09d36e8349b335026ab4194898d87f5bc0e5814afc2e15191730cafc0ef7560bf1646f1c1e81fbe9ae983de56f3900d0ecb94d54d9f646de38015488b23e1367cd690c02a3c96a05ef90790a48e0193811c790528c3d6ede431e71e083faf6280682f06bf52bfb76cfc04d6403ccc8c5e21c0a22a8814cd0cf701f5c9cdbce2a7b870a56ed52d72280b3df849fa5e57dcec0404f064331ebb6dc9cfb8a60687a560a950aeb2e823d0bd0b00fac4e88204ed88a3d88e569b0f403c9e91f88876fbb37191c2a8111e801f777c430fb798783b0ce3f7de11392027ef08df367828678bfd61540ecc748b7b1dd587864df09a8a40a011c491c0db7d1e37da3b7f5c80588be967df715537b4503922d52a3856a0c501d2a72d6910999f64b03300603aa4586dae2717c783f5bda95ac802beae55aa83d6dcebff096ff96f655b0f3b68ca69b09f27369a71d25889b003ba940feaa280b0be4301f5b4bb51c7bcffaf40c85c2322801acf98355c5f1b9bd017e88859be40af757223815888e66b42503a27996f33b2ada46b30988435578366d2b582c890d127e3574da9f9706989a00a1ed481cdec2edce6411ff88fb0efd68e3806056ee744a39e4f3d03412579335f30ce590efa979a502c7cb2cff2b8fdc06bca2008e3724f213f8c37800137fff655c320eec741310b8df9607887b4d4dc61ec769f1409300072aa4a28bb889e4818da87d90f9ebdccb331c014f5f16aa496d62fc2280952fe811b481821c6d1c07c4d2815c93c40d47e05a48ddf1c3dd1d42bf00b24c10233380cb9e61804f10ed4b17aae64ec0b7473c5e1a5d9316588e00603ece5cf7c753af408df51cd0bb5eff9b078e05e212121f6e93dd27c30321c8852ee1694cf607e5806e2fc5d61573e2364530455014daadd48defd61da18c37a37e6c752eadb2403db97beb01de47126080259c2952a80f79bbd004b3852a5501ef377a02ed2bd6f1215d4a5a232407b36dbdb9d917f997e072d0615722b7765e3f7e4e6a70a5e1c128402734ae504f62cd719ce177bb4627d103714823995110769cc001bbfffa1a052ec2a517e83b063934031b85504641b9eea6d8e02d31525a53196d6d9af4b03dfb8f7bba671d80d799201a8d1d0896af349c5d5cb01bf797d15816fbc44a18140017c6c1d7085423749012cff2283fe2881192a3819c380849b5ac058dc51c0f3d9802334ffdc7e688e0452bf1f04625ac9e575240cf93dc4bd948c0747e071ae524aac45e29e5b47038b49317f0348531fb8a06c2b325594f15dce61140399a0551e6550f69e0819dcc03a0110b70db0c502853645a3b49b2b6b8205e73e9c2379c10b2543037a197afbd4a2c007a070667f1dbc152a8e3f031b66ee3cd6120a19f8060deec8510f5b1ce410390526e8c706b40f5da39a0666643ad861431842554b02eb393b6ea41f99b8028adceb63a8a65e04cb2c088494def660ca7bc2f09604fb01d7f2c97d00e402f8bfd3e559e8b8808601ac234d050b14eb703d18340666580c103b69201818c767670c9b300b2e6ed3c27b25d720258b1f2219a8084ee246f44063565ded3013b1dc7d97d69014c430ca40d0c08154bf601639adf1aa6481d77cd078457283ebd014dfc537467c2c160b4176aa048a733f19a30ac3d3f033a3859df3df0ac64803b1ad0d72aba8adc0d04b77be1a56943a302da9ffab4439ffc407ea2ee955ce7a606a1fd5700dd36c3ce456cd60ad0cdb7152281c06012f180e03cd990c0d5f9432366eb2125a01d72a3a8f3b2c3843fb7be9824a4fd912c9687daa7082393caa00659f61630eae8d3bde2e01059ceac31947d66819992650bbb55210a1bf30bd80eaa125d36437749eea339534b6b080fdd71d639ca530378a7259bbbb761ef1ebd2bf88670bc6845f975022bbf6e80a4b993cb99e0d61c491a54083625b26aa607d7010f5f347c906089b7bc94811ac454f138ec0d932c0814d31bb8828606f2b0f779716fa4945426b50ee2e4414305ba5c6b397d290d0d2347f970a7c763851016a480ee436bdd978d0eb7635ac920879410026fb51f8e4f508720627587cf74008c402c2ecf4f2854e635d8607b7f03db19de60c7b2bc2bd6182a79bddd39997febf202d6840da7228f7d1b274a98a7d6c01ceaf82cd12f719c7f0006cfffe5d9b4a634d21dd802aec9015877b793c81a869a176581149e1ad8ed48ea5c80c9030f0597e2cac1d72c618167f4fbb0184de05ce71c080035800217fffe7fff980005800038000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23151221460) (instOfNatNat (nat_lit 23151221460))) (@OfNat.ofNat Nat (nat_lit 23156573664) (instOfNatNat (nat_lit 23156573664))) (@OfNat.ofNat Nat (nat_lit 52057896192867886260945343724960084936382482325601565905899177965643354643194549607388935937728373106642461472076965389404962261737722902594368586956345151653074660484349949652534356949680154957511407053296761957515820664103136115487643545803021480573852426698703255852937440447058822669954204614317124580332095618827549183162253896553600203230114206410848583588041805592668155587040389311549565217454675094816005925807079023833900508386807211850011987940484326369657630107732184548877212768123465835089205184184251894711950901913086516975948479042687308903732219253237189536358826382137946307864146787698378700058481901252490776923390788467499034571938754408832930112967591566081706791307667825819866553785496144521253739454975185710262495550502550085809667187001255715067651052623909638067291299074903392036724550452292509053685712419086302559758072602408927631622144774472143037723395482697235130644121198309485754034735951845277007250936464050060474297792398016521142922941360317219526320871580377147592962864539874928267677333389560640426949957044920623354366925543741069392983609911588903063169904798016836333971208055224528684571409164615833229884049402995509501159343136547076977539072373225507221444391185525311050542838497524481991340433816649036327452338984802394587457439949100199744215738855912030898603453108774475289011027842958613007395726594027406124020025846777287859486900425711781993919153281593640047150477344866735057177429436953151952868568483556529580262463376843309232681097354996653354620527714899378755823527148554635820824029266278153447886573322624495244100207928614162522166207020574309276132403920748418870431000840545893350208407054463110653823471885517992723361015472002770822947398739861500776571017839361936910539777755221770882454722153017452199869377198290152367959694396812250472708607418637361311779194800030237070982289403467682766148153834023190161905950517263515741315641272153434749121231514641914563715136933372758163110095320061449484862193798655574958787052081927569971450386340255386000412478600490971002819225889525937716125324821182365525471923009522445668522472492379308911899275372341893918688068981330213156658863186326685012612152842810372593754686806175240457559721995256060481151840170817829846501906784076499359913878991807839158133159430698966646381884206875296291755387322396426943100920444528066792202460878961143868557207292099022777410282527999244799972688085462286644496180941324500108004534098511131408811614433208714986753654128647676470574399913830911801327917878055623684703872889919849948093311526378694227150106651454908198957680320014943118578637350298879456752284484548027315561010384628165333740551032729239808906019488642892397025130523102236339575816053479167643861937986124667329918846978993761903739109637822589908334824669254002497585932741352850942587643596971124649697277628704239793911447719047566856885683890821044327982501406943527436109029902640955691390552604203903136059885349480193990222558762102021875362899720373109821034242509827519476701843757439448249165026820216914036716217725095682334867219887778984408478733667857309347145495155751698821912517085700989975209144821630821028932625697502896117436734663942723851161683708247413462991231505000456369525797130910187404250886110385685394731829026701064460072173464220974455852551665523014228275015954541419161906152633180473227316769207210409715250804133786174294214290614932768271546841942055257774575703657785726336498666253134214016923155993496833675723733553359586767086179069837658188769165734909378009482566407771396113352391207921088376698179553274382747255202614818135297822760100707772086494220966368603950635425217892622058522476140024763847723630471651758335508473696474757263890931871539725868722856871012728157791448807823848566931695482948489570218685939728172046705586947522639942148538563615510443370183909585585596318516722563094253356417506210374524562340536252332769285) (instOfNatNat (nat_lit 52057896192867886260945343724960084936382482325601565905899177965643354643194549607388935937728373106642461472076965389404962261737722902594368586956345151653074660484349949652534356949680154957511407053296761957515820664103136115487643545803021480573852426698703255852937440447058822669954204614317124580332095618827549183162253896553600203230114206410848583588041805592668155587040389311549565217454675094816005925807079023833900508386807211850011987940484326369657630107732184548877212768123465835089205184184251894711950901913086516975948479042687308903732219253237189536358826382137946307864146787698378700058481901252490776923390788467499034571938754408832930112967591566081706791307667825819866553785496144521253739454975185710262495550502550085809667187001255715067651052623909638067291299074903392036724550452292509053685712419086302559758072602408927631622144774472143037723395482697235130644121198309485754034735951845277007250936464050060474297792398016521142922941360317219526320871580377147592962864539874928267677333389560640426949957044920623354366925543741069392983609911588903063169904798016836333971208055224528684571409164615833229884049402995509501159343136547076977539072373225507221444391185525311050542838497524481991340433816649036327452338984802394587457439949100199744215738855912030898603453108774475289011027842958613007395726594027406124020025846777287859486900425711781993919153281593640047150477344866735057177429436953151952868568483556529580262463376843309232681097354996653354620527714899378755823527148554635820824029266278153447886573322624495244100207928614162522166207020574309276132403920748418870431000840545893350208407054463110653823471885517992723361015472002770822947398739861500776571017839361936910539777755221770882454722153017452199869377198290152367959694396812250472708607418637361311779194800030237070982289403467682766148153834023190161905950517263515741315641272153434749121231514641914563715136933372758163110095320061449484862193798655574958787052081927569971450386340255386000412478600490971002819225889525937716125324821182365525471923009522445668522472492379308911899275372341893918688068981330213156658863186326685012612152842810372593754686806175240457559721995256060481151840170817829846501906784076499359913878991807839158133159430698966646381884206875296291755387322396426943100920444528066792202460878961143868557207292099022777410282527999244799972688085462286644496180941324500108004534098511131408811614433208714986753654128647676470574399913830911801327917878055623684703872889919849948093311526378694227150106651454908198957680320014943118578637350298879456752284484548027315561010384628165333740551032729239808906019488642892397025130523102236339575816053479167643861937986124667329918846978993761903739109637822589908334824669254002497585932741352850942587643596971124649697277628704239793911447719047566856885683890821044327982501406943527436109029902640955691390552604203903136059885349480193990222558762102021875362899720373109821034242509827519476701843757439448249165026820216914036716217725095682334867219887778984408478733667857309347145495155751698821912517085700989975209144821630821028932625697502896117436734663942723851161683708247413462991231505000456369525797130910187404250886110385685394731829026701064460072173464220974455852551665523014228275015954541419161906152633180473227316769207210409715250804133786174294214290614932768271546841942055257774575703657785726336498666253134214016923155993496833675723733553359586767086179069837658188769165734909378009482566407771396113352391207921088376698179553274382747255202614818135297822760100707772086494220966368603950635425217892622058522476140024763847723630471651758335508473696474757263890931871539725868722856871012728157791448807823848566931695482948489570218685939728172046705586947522639942148538563615510443370183909585585596318516722563094253356417506210374524562340536252332769285)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece526_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece526_q852_oai
