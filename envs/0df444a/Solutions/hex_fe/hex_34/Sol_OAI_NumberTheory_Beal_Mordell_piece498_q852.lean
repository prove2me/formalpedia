-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece498_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:42:28.013384+00:00
-- url     : https://prove2.me/submissions/22ca8420-f089-4a77-be99-fae963555e0b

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
private theorem piece498_q852_oai : Chunk 22716550012 22723661764 :=
  certify 0x4fa062dc08ff8877e0e3806e705e548b8ada9c3c5001dc796d6a291598191ad22c2864474b13c5014180a0c0506011b7f61d74f64a2e881cb03deba156c6944d15d807e3a7733463e1bf79650d100f0b585864c4315b7694fc0372a953cabdbc500f9c779b6ef8ef24fdfee96b819ca3e9acec0ab91046a93aa80623a45f8e01cc07d4d0fc72a59485aed3001a0b0cef376961b9b958f19d055ce9539c700b4dfe63a0971f6873cba339ba066e16cf85909ed2e3f2f0bcc21b23fa456ce648055da174b0609798130c00ba3c5a4a2ca31284463c6a80ff6b7fd06aa68adbe0fb5e897a93abc0ae17960613aa38273e3ac3221461465407e5c08e08059d28690dc6a1894b1433c089d2f26ad3bca56df647d02017603d3f49ac700f3d93331ba9f2497a00a60350260e3d4e720d20b54061a138515ec4cda7a0ddfb88e348a6817fbef3c00ad635884fdd66548b9a6ad67fb018a70c000309c5887192b5760130af94c6362cf506b3a0b54045d52ecae7f95dd0244b3ff07b769802c300fa5d5058e2b5981c41a71c811b69072395cf00a7c0dbda9699d2d79e380fe884f5a829939cbd005b33fe77922c8df6cd90e98197dfc040066a96db8345080fa96200e03f2099e012c57a8f98aa3280014800018004280001b5f118acd3f179431e79607c11610aa5969b4ddf1408189aa65be73b77ab6d96049aa6cc1c9f05949aabcb02d23f91cd60c3f46938a05b753783370ccd9f31d240d0e2993f7f929296e08e04ff4a9ee3ea20834f5c700b687227d2df839a2b292073aa036a5663765ed040032f47973c8e1154ea2813378a193ed38ff469450000385b603ea404efe1813ad32915fb3d62def0c014a451c94947f07e6080580e3c295901e6dc023f81a160c91d66039846a58218f0e047040800ae14ccbad24aca08124dc6ded403412dc70c07308217bb01a71287e014f850dda39c6fa99873340f8455b97e81fbd97d464818e92837f1405e39d4100ee94a8adf4c3bf07eda580edff5c62e762b82bd00fc3f9bdc019998a5f8083f86cd6a25ff903d0289b0157ee421c20842381621c1a73a8e36bc63c500f5fad7bea9841aef0cd6780515d4a9c65d22138fcf3a16a55829c7d244e38061dc9138eb30e66ef4501085d73f61be7d27204e2abf8bc1f54f2b3f008df8ee02d4bf57796430daa05c734dad8590c7b6f77dd2de111a861bbca18025124c5b1b2496d493e52d503b4356c61148ee271e51f14e7aeb68fd6773e4b0076cdf79ae0c00b888cf8baa073d931e142e5f8b6f585ac36308cb9b717618004a0092689f3520ba6311d5c0da6c140159790da761b1a8976effd4a54c1000df67b0a6a7fdff7a07d5a4ecaf0bfd0cffb14030b3c1f05e1e7e37601dcd23805b139efca893f440f547eeaffb81d86c2fd6334ebf167227f0c02eaaf4275deacd12ac39a92c804c4eed5c8c3b705bcfce2c244f1cd03f90377167807ca8146121a4b736fc0d61736646bf96805274bab057d6d894657f15503585cd991afe59c4360dbc3a22c6f7bab3240cbf03db9cd5d11a80a0c0cbf03db9cd5d11a74a0c0c184f305cdf96624833f9df4333784bc8c9010ce7b48f41294a67a0090b1aa0b716780ada69d55402bbe2b95f8834da747e7b964234f3ed2f56d4d0154500edd935563a110def1937a9be2cc5023f3f2a599c16a05d805c9d8a86c8f44ba41f1c034d8c95089955813681ea22122dc4ce430164ce99fa7ebbe45d805c2e5ab8c51d78b12170f4c0368c574723ceada747eaaec4974468c8ec0d5dcd0e48e4d4c00214000040020c0000177945bf852f7dda28fcb03bc33dc739737c01fb638070729214185d0040f42cd01a874e60348c5261d18a031f34006147b0fecedc70060fc7692ca465b42c1920099816b7eece117fab14095db22e6b501cfd7386058dedbfe2b9977e9ddf2408004180034800057ffff80002800008000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22716550012) (instOfNatNat (nat_lit 22716550012))) (@OfNat.ofNat Nat (nat_lit 22723661764) (instOfNatNat (nat_lit 22723661764))) (@OfNat.ofNat Nat (nat_lit 31536162828071591311466494882959364223191965277979061855429569553386787366828052963326346490968218989395937991634859892976834433419220873194699589219801920712128897895799069016547945356779561203153420095622668273117797933290428385563608814588242700376365260520104359112155645706987992594975090636989725943073469224051221004444384368666807107998390956850669536387667051866150741016298957683303689534154617122335372534463927641852631432637369301856137543328489471611449013050728197974291057392341953255185982053052074420121836067357986416619714244092989702164877985038250348281092224709025944952534839895164621829084880387712316128902509573951800042834858045125080116373318260812871680903254274419322797235653108592853242900733025965385973848936260314231192130498849708180500518645144771906593298582462735360971397805763536557084752213221283699928957958134655063207363056022121419773045739619963906028868289956900872322605446894193950373291353953091163629361131737623351841676796878152745049964731176707970388315914512324043384617790566548490183833573359713058698420664712658650241737298595104884507740899122340302861185252945640467139561577067761947288072713498034595817223283147895375582658250182970195790095496876713515555482889893583904887325601437206896741158098777717655990920788522354287729447965873196044455294408734168508025005976819605077079587844698866232413658728658545301231778283302819098364466658251143025117702955307721415188282484167240312972979538457782364902717466217079987660563508095919052564989180564069675374459040128213729818258665723574529663991447201839935421294039041930770208678629759713464435984763345148247093119349931042057798109392749238384667271169604457718150148593598391445470662054633847592072661944542221199407062733301301346368765132033773793661996428881976655469179231917927868435240618837528310884204727822343100794010335365096044952521134612214587573450578547967165162201031901203869439278004031196813831291021462751967787711178375725439442267265290939106066714915762998971400030941278251251793946200702070004744010148138653419067318284320736196673318902440061973608048483886837548678044815926036251707933328235279490571195051998462605806063452643230125535334352302970078991676916029399216338565187853737605750206458624233719404937334018077178585625989022230738746799503459354712610771116022890837332924947114652175919998613653419821284753220263375186255744927866054027113052635128467662859804324311481721770860478648370469231597194817515506645489081842068405119389959823854101146307716564213978829891027228984059754172045916001324221519863791678397576095603110690070183541391230384103429766585325106531908359265152891029821401532341626924087382590659869134080748393681130454051877384480626729587553117174792520588628089597686611040402934940299875034322644751565853041174187206300952145143419073713552913012260451001305920538688807188778220342758399648574278818587436028266190000893603303701842683059831044245454496326497561237435283577552700048437622137805254402224964136727266281861206383400838607321964016617394285142048498263516678566362452248613886961701076206133543701347059713496550456293502853436966780508863965697336523362075756500802992158076531718250833194267937357996627778844040873262682111727117153685585727489924895349416883672199322820086732637625665123506414544904694435439234449048763635349425638596756311118166634081355061001895542789) (instOfNatNat (nat_lit 31536162828071591311466494882959364223191965277979061855429569553386787366828052963326346490968218989395937991634859892976834433419220873194699589219801920712128897895799069016547945356779561203153420095622668273117797933290428385563608814588242700376365260520104359112155645706987992594975090636989725943073469224051221004444384368666807107998390956850669536387667051866150741016298957683303689534154617122335372534463927641852631432637369301856137543328489471611449013050728197974291057392341953255185982053052074420121836067357986416619714244092989702164877985038250348281092224709025944952534839895164621829084880387712316128902509573951800042834858045125080116373318260812871680903254274419322797235653108592853242900733025965385973848936260314231192130498849708180500518645144771906593298582462735360971397805763536557084752213221283699928957958134655063207363056022121419773045739619963906028868289956900872322605446894193950373291353953091163629361131737623351841676796878152745049964731176707970388315914512324043384617790566548490183833573359713058698420664712658650241737298595104884507740899122340302861185252945640467139561577067761947288072713498034595817223283147895375582658250182970195790095496876713515555482889893583904887325601437206896741158098777717655990920788522354287729447965873196044455294408734168508025005976819605077079587844698866232413658728658545301231778283302819098364466658251143025117702955307721415188282484167240312972979538457782364902717466217079987660563508095919052564989180564069675374459040128213729818258665723574529663991447201839935421294039041930770208678629759713464435984763345148247093119349931042057798109392749238384667271169604457718150148593598391445470662054633847592072661944542221199407062733301301346368765132033773793661996428881976655469179231917927868435240618837528310884204727822343100794010335365096044952521134612214587573450578547967165162201031901203869439278004031196813831291021462751967787711178375725439442267265290939106066714915762998971400030941278251251793946200702070004744010148138653419067318284320736196673318902440061973608048483886837548678044815926036251707933328235279490571195051998462605806063452643230125535334352302970078991676916029399216338565187853737605750206458624233719404937334018077178585625989022230738746799503459354712610771116022890837332924947114652175919998613653419821284753220263375186255744927866054027113052635128467662859804324311481721770860478648370469231597194817515506645489081842068405119389959823854101146307716564213978829891027228984059754172045916001324221519863791678397576095603110690070183541391230384103429766585325106531908359265152891029821401532341626924087382590659869134080748393681130454051877384480626729587553117174792520588628089597686611040402934940299875034322644751565853041174187206300952145143419073713552913012260451001305920538688807188778220342758399648574278818587436028266190000893603303701842683059831044245454496326497561237435283577552700048437622137805254402224964136727266281861206383400838607321964016617394285142048498263516678566362452248613886961701076206133543701347059713496550456293502853436966780508863965697336523362075756500802992158076531718250833194267937357996627778844040873262682111727117153685585727489924895349416883672199322820086732637625665123506414544904694435439234449048763635349425638596756311118166634081355061001895542789)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece498_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece498_q852_oai
