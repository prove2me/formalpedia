-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece360_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:52.17606+00:00
-- url     : https://prove2.me/submissions/a8648460-172e-4689-8794-0b6e23929080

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
private theorem piece360_q852_oai : Chunk 11611045656 11612055316 :=
  certify 0xba18733f5eca6f561cc702b24697f6ce4fa1d5f81e974b88a6e9c3423c1019c80b746227b4c8156380021094d01c13e6b9015ae011ce98d2447761806dd16d8cb2229f3cd0c07eb7c4e5f7d6e6dde80066dd89ffe752470fc0b6b2ae9342de631fb5196060260e46d5c0ffd07bd240ed03561a55b1e3bde80c540cafe3d8add8ec0c5018e3a2c607094fe280b97928e8f74269f2752c74c0c335c5637a5cf95c7ce002b5a264eef1f970c023b2a9f408df6de5cd996051cd3586ec422a62bf011169cd98e5ecc97a1b67faa01fa5291ddc30cb2f8bc1195168224143f58a0090f5487cfeeabd3b013f096e8ac559bd4ed4e5a207cdbc99e241faedfa44071124dfb97fb4a19a064b42dc4775b805bbb14046717e2f5ca5661a918e07ea50b0fc558ac34795193dd8d75d9b3f9366814b0a539e217bb53bd015e266bfeea45a7dff8a85aa06c6501f9027b38d382f5e1211b5a899dc805ebc24236b5133b9035321adbf9b8fd0242a798a436f860c3615ee7ba340ca3f444f2642d66b09602225ba482a9322f25e3c974b88af0f55e68097c289791359789afc0363b98cea97b2269e81efc7b573b587ab8e403a0e657708a971497fdcc9bd66505944d47554a9cb4c03b944125691c51a6f9d57fa71771eb373c03c0c84b5394f793b3392a3279e638d9052980c47003cd3320f3d555d000c8fffed86cecabc7bc889166952c0c889bbf7f56de4896860611fdc15a56f90365932403b7075711e1b97d8902481b73c4b041ad689d4cf12c064fa31b74d8353eda52480ff09986a9cb5a421ce92c0115517fbc7d10b007e04aed73134f7bb09e44b240509d5e95f3d630b6f2281b4cd0722f00f8f6bd03a3021026aa434197a03a018f995ca52e88d84702a6bcfa197ba4ff2998a03e72959f7c350727f64701ffd4f227e236301f9a38115e430238bc3aba441030f73cc8973c5e63021813b6b8194ebe672cb30c0ed2b13fb0b889ad77e06b0603746b35979d1040c13f72f7989d865060803207b76ffda2bc1f6012c03df88e53d8c611a1e81f0c66e01c9c2eec17a92c00949c7591f8687d47e062f8f454fde56459d0324024dc6ee30a884eade81e3bc3c5bdfd5b350187efcebdb2fb34dd80740db8cee882951ac91c0c80d9095057f7ac76030aaf59a9ac831bca9140aaca658bc2478798208129e86edcf8859820645016ef20ea6c1f1aaa6d91d0cb204516efee9feded8e3f30148e91e710decb28602b469c9ceb2681aff05ce5b640eba85f3477559c6dff855704d1e40b82f6b1240373e6946024c8660203ac765a93e85af42d745303a7728f88d30f869d91b0a91bc583e165e9924077dcc5b85fdc5e060e94f3ca05d4b3bb01bb91588cbef6d05d80aa9e54a47ba05c371125d1005c9e27bf3149770b05c5d0e6b9be183d0085d94813f0eedc1d80fdf210dd41f4d27d30c058ca5e95d390e0f1e4d99e06da6cb4d3321d58e3f7b38aa432e9336bc05e48188147bdd4c3a4ee68c500fbdc8d12f3ec1784a96769818e85268b340d8caebe51a2c8bdf3a85035f9d39e0725bd26544652b2d53f93fa4deba8a2770e381b01729884f2aad028004efc68f589428606b1b9daccc7410ed6aeb36ecfa54efd0a1a95273ab58daadc16f1c63347b89d5cb5436c0ac4ab7d228ba5dd75fed2feb818cf354444fecb937b0bcab029dffac3acc8c5f25fb726ab2939c50095f538a7ca51743194e9eed7935803f034e64e05b0a7a6007a0628a9fedb05908a59c30142029ebe05c2774f7d516c813c038d0179cd5201871be918d496287450504480a2c78052f265f3aa10408d465e6a904d7af1a09f748afc106bf036b913b72f08ba7fdbf4669335a710851ac2704b23f650b555746e7ced915b85c95ce98026e36f7127b8f34f0e08f1ab73d6e19ef2181ec72b8935ddf55f9b82994955d3d111ae453bdef0e64962cd75d4ab6f810699c78f9540eabc4e1b7d755e9fd947db2eb6b3e8344703b9f3ea41c6ed21b81dcf9f520e37690dc0f47fe9d43b9655461e22626e16296832994a4f3789cf830c06673b04c69c2e8a207eb1c3235ed0b3585c85b805782643253a9603a250f6eb61770b07040c8be8578ddae0c475259168b40b0b8dce87a47c20a458996d3f9c14443c7e7f3caadd022c81fcb43540c20edb4fbc1a5ee55532a2ba9228e7273449610199704a23a86837ac9aeb1474c36bfe8d68804e0b4b4ec5a0bb5800777fff57fffd7fffa80003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11611045656) (instOfNatNat (nat_lit 11611045656))) (@OfNat.ofNat Nat (nat_lit 11612055316) (instOfNatNat (nat_lit 11612055316))) (@OfNat.ofNat Nat (nat_lit 13422706011014001541555653557875730978210460810911310154848256891563352788805221773022185102179124990411501482336315423871760322385676989084680560923870013901601048989699556099791627526922940337958509430048174435658183858969993223740859891534986205574328328238511082813030431464561698235709324851092837370355873765543528601172840096002621407615963206944132340708103249481561668568081434507640898261075952990506866935776656924517703714070008599750845017159995394647431025739126437089883185478136576533504887208048540202405306353780321802338003612605748456009342210195535286155098453247480024961995409832349388592074044488512169553662498924974169990209625753299688158705895249545927572899723389584111273364736287816361107625906193035047318997797410000643874254360720142509013245041244134940346513609055739309805777132472437364779412363455151204481337076228181812627196587522955353790933895629702168295234084469667531681657576908517607644425196655452496637390845869486885423732472007665403489526308306476418758847948706913168687912375745446963437851038439602553682127968490826466406732641543593788241524033200032472871835099942151641616027860509088411429385051659050926015994592899053754975705141107780521213850352397012950470829009656114310174264462034881134613355236876435379802107294358282536048300577764979492920703968954040103734322830824901754089022637510558951767337282148852533248217678681196616057758623111315592693758208756526788209081489981584572558592660168444087593838557615770788778293534197627828214859077639844301204621863577767592748576781329284710730042325601290507822115103962488579679069528102892604428384446814677570355418848581137244926931448969506958295286187577232533330842249391047573017971883553647705986754148541004286713503382931629025977446861492626492124333928502568892627309960776776559449398120934632200893017820460609089879080604386438344971482040988712447556010725461971095548168067935146109790901209544170426214963630401796431970822179029298597083667289920508680301355515399104361106851219616018610765013419351118156155201504528116952968483421322559934633634210651755526589531941595015817128190197613457111712483684996538797634322194003437894683345498992522457443180799217674545069213324994526957974812892029852797940962817430246587800174003815727499839131182136494776868919416830271329416082061036541155224559770088584273757757012562407425760422818135010591155881685071862187883135267014136967021836802994727358057483534428740090638259442849626282436927164380927973882253121964369005224552514138559029194058812820096483606222593950930280112148652252979494408187535701182596994114945217262165628232014412551003373679185674511807760507221751185130949233094593631915309521333615192514925588451188319445542392246045509844835047242550077830202487268786089353535870930245980054886208011224583912337813795677108429513809943659388263232159194196131292221768753483156152902803486067398157582370698159737458031553708398400960080217246027211893727691882025609840441560673257993819372114213754631984468419564265911762035992362621085252570957622874251251188094066196459297979214825471539071566723448830847967548512720523841473863838723762738926427445924219102563358878810586257933968224661951223629124750729582318383541984670082987721821137497393040277622537773556932056231114714420617382578385239543794452702754257485168469796712301087869930887548842889579648094635940586651255182141254123647479114685527532760731661506749662491888209218643267127686845313196651899899797124538019006453661763033278638604051989759466784410123134510092819055119331916749619817384288696929992571095326883537212313953543311575246377003240610515963981327461574869996144789677353381471105762234582484795516929899778724749075322893741473258700855236836334847834759203693935621020254753399976640927505850790971954247353325476862941203874536869968527297737090231038491656573703159810) (instOfNatNat (nat_lit 13422706011014001541555653557875730978210460810911310154848256891563352788805221773022185102179124990411501482336315423871760322385676989084680560923870013901601048989699556099791627526922940337958509430048174435658183858969993223740859891534986205574328328238511082813030431464561698235709324851092837370355873765543528601172840096002621407615963206944132340708103249481561668568081434507640898261075952990506866935776656924517703714070008599750845017159995394647431025739126437089883185478136576533504887208048540202405306353780321802338003612605748456009342210195535286155098453247480024961995409832349388592074044488512169553662498924974169990209625753299688158705895249545927572899723389584111273364736287816361107625906193035047318997797410000643874254360720142509013245041244134940346513609055739309805777132472437364779412363455151204481337076228181812627196587522955353790933895629702168295234084469667531681657576908517607644425196655452496637390845869486885423732472007665403489526308306476418758847948706913168687912375745446963437851038439602553682127968490826466406732641543593788241524033200032472871835099942151641616027860509088411429385051659050926015994592899053754975705141107780521213850352397012950470829009656114310174264462034881134613355236876435379802107294358282536048300577764979492920703968954040103734322830824901754089022637510558951767337282148852533248217678681196616057758623111315592693758208756526788209081489981584572558592660168444087593838557615770788778293534197627828214859077639844301204621863577767592748576781329284710730042325601290507822115103962488579679069528102892604428384446814677570355418848581137244926931448969506958295286187577232533330842249391047573017971883553647705986754148541004286713503382931629025977446861492626492124333928502568892627309960776776559449398120934632200893017820460609089879080604386438344971482040988712447556010725461971095548168067935146109790901209544170426214963630401796431970822179029298597083667289920508680301355515399104361106851219616018610765013419351118156155201504528116952968483421322559934633634210651755526589531941595015817128190197613457111712483684996538797634322194003437894683345498992522457443180799217674545069213324994526957974812892029852797940962817430246587800174003815727499839131182136494776868919416830271329416082061036541155224559770088584273757757012562407425760422818135010591155881685071862187883135267014136967021836802994727358057483534428740090638259442849626282436927164380927973882253121964369005224552514138559029194058812820096483606222593950930280112148652252979494408187535701182596994114945217262165628232014412551003373679185674511807760507221751185130949233094593631915309521333615192514925588451188319445542392246045509844835047242550077830202487268786089353535870930245980054886208011224583912337813795677108429513809943659388263232159194196131292221768753483156152902803486067398157582370698159737458031553708398400960080217246027211893727691882025609840441560673257993819372114213754631984468419564265911762035992362621085252570957622874251251188094066196459297979214825471539071566723448830847967548512720523841473863838723762738926427445924219102563358878810586257933968224661951223629124750729582318383541984670082987721821137497393040277622537773556932056231114714420617382578385239543794452702754257485168469796712301087869930887548842889579648094635940586651255182141254123647479114685527532760731661506749662491888209218643267127686845313196651899899797124538019006453661763033278638604051989759466784410123134510092819055119331916749619817384288696929992571095326883537212313953543311575246377003240610515963981327461574869996144789677353381471105762234582484795516929899778724749075322893741473258700855236836334847834759203693935621020254753399976640927505850790971954247353325476862941203874536869968527297737090231038491656573703159810)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece360_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece360_q852_oai
