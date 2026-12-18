-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece629_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:01.642558+00:00
-- url     : https://prove2.me/submissions/c6c94439-895a-45ba-97a4-88f4f2c47701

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
private theorem piece629_q852_oai : Chunk 34093931592 34112907024 :=
  certify 0x4de890e013ed275a22180811f0a2e3385b88bd03c8827a15703ce19dc638037d1a04c259d6a325c500d16b05aa48e8c0d43a09a01d69f0341734fd16f40c736b197f4578531e806d65b48221102acafc0c6c4d73c4e16cd50bb42681830922b5f276a783d00ea85b3e52aeafc350d92049c0714175f712dbb03b6782c7f619bed472180780340c639d955ff13ede55008cb2b5a2d1da1471ff19820eda45b82083040d91bbbc1854bddba4d89607789f401467afe6710403ab0e1db2878b8abbe28079868671312b0219e094555c04740b04cc892111c7c22e5e5965c8660052bb2c0fc5b434a26365db4000d3ffff8ec9f453468d6fd2bc34b00d090a50c69ac1e4d3692010830199e60d3ccc9040fd180c1518cb7ee0b86062766ef2839ce0183f0325702f562a2610038206034ed36262ca795bf000f53d744cc7123bf61803193dcbb24411a6ec00ab01015efd8ed5728603c47df65f671a6aa1430313883d8c58e13f7201e08d21442c47fc095f4b006e822638e1ea61ac00153ffff67ea438f7f82b5ebae4700b35d38cda8b3210d409202f17fa1a666e5e763012401fa39c5932c852bcd62803a176cbd3a0dfb500cb90bd85fab23851f8086849e9775b4ac0364502c5b95b01280bfd6b8206c5c59889064cd143f03ece1ad4ae11a2e5d801fe4644a408b9a0ec0c237c01f0f9081fd7e008f70eaff7df0b5a3f02c952f028d32d7dc4c8a01c44f5d2dc5998863f00f31d5dbd5972db59c743298059644b08eb166d8ebf37ff0c69d2ef60e7236092a81876e3ff5fbde30fcbe6b0228d85862061c984e586e2d97e1f1400a71da9cd4f61f6747d5ed6c81f712a66aa360bbfdbdcd8bab48dc9d70289606c96d47d1aff0f0e4035c9696b0ade156f0ad18a60609641142d17690e3a93c3f8dee53f04b77e074011ea672fbfa8bb00cf3b1dc8bbe65045d8a06843005c0346ec34800297fffda9770d429d9dfda6cc2481c8db6bca42347e0b94501878c7f6cf8451541e181941c65f08a3906e1b2b2c039a58e4fe9538aa760430eddeebd1e0cbfac302000a5ffff7e480f8a25a8a97cd0e258169389b4d8ccf4916c0c903ffc16379f13d058b48a028065ef92bd28c40f2373dbb78b8077c312481309082c21919c588d149005f9c09f326989762e09201bc53c482f946387443028ab447ddfd9b6429218027994f1fa5e946a3d030ccbc6e17d8fae57a07e633b0c8551570bb0273cb37828ba0960df80353ab4a513a401936cc9031f2a4be0420d11720598469a1e9d17001904008fb89bc6f8befcad9c9601d6648fe4cb51b63afb69a0c9135cf7065d8100052ffff8667f5130e15c73190d32c0e7a806e68c43b4ca58607f01ac3feaa0d94dbf021146159b6950d1744a3815143beb0b0297fb5af1c00763f21a2f254da8100052ffff78f0ae14165962b4f8e44d0208077b2d398d55ee98e5812707e572ecdc1671e45022c56f9696b901fe4d23811fed76115db1c960524903481e0be40d8919a2863818a0e7d599049079d2849006e2d59a04d7a2ea9d8a071a0fde7c8fe948d104019424e8b5c99ede5d86007343e735e93be08f40ea99a9990e859b035cf9601c63c390381dda91053240d87bc6dc8be47927026481ca292b3bc8a0b33900d865dbe13cf808d7a02d133f6c77ebaf002ce4f6ce6266777d709201f7430494244b337002210293ef84d5ea5e181aaa09b613951332ec02484584d956872728628073847d0dab61f5b900f7008faf53a836b7f2381b2ab8ecc5f18be23d02000a5fffed7e32387d5b9b8eef19a58003a839ea85a332bd2c502d18eb3b5b43b7cc2a180451f7da8bc36b661c1036086522e955827ba8b658193a8f0a5a098a4a1fbb2c073f5635e8cbcb7b81564807c52712915f115eec03339ca846834c21de8051091f115c3e52dc08002980001800007fff780003800018000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 34093931592) (instOfNatNat (nat_lit 34093931592))) (@OfNat.ofNat Nat (nat_lit 34112907024) (instOfNatNat (nat_lit 34112907024))) (@OfNat.ofNat Nat (nat_lit 104543273450950851664793111503651644524396203459822092942819738263137758437098219318304231381625649236877938197228409762229791758842598293361422988504898343418790324575002541722463149884700682218831003937360472091043724509187669143895445078573180090956186927017794847271376756336147705112540559028422292798677198552421594907789772490951532271927549439490431659858668468736557836283343612571216766021748999086956843550913614349949347548249201474239320399304687648399670032547491684451919515437614397972671612362447634853619536168929030762480147329879282132903969968264428446683502429458076214027498587510991916237060318716844279024088487464141184186607857363269896561616071579389135459736077039901228051723814777883576366085244706291944624598681933031751809469644195601496373203563610896378907909141499182819510364361527237137404034234380670354822074670983932961059330875965440738600111201569212751094241113402549725083806497934089153899443040571114097123276951102140313754492808288381658672459194561716573135832108328971776153215790661243668408966373644351005163324725662714882290237059636884228810873394487445369829912527004326146618979959178163214616766274978527367193377616905803834930944993591239457373120765785719807154842777374043590893147712465481233293012323891281566543889246196424236704968105724424766176342942015380239706360768100136944612220170107162131894755372776614964412448330328202345467074744568013453968159288709379250424378374440261222218735419306091942542871345590587100087061951441935309795006071328396174077298503044449821969495462826361289536066688968288986079517950527158502942788915326739824066069794809468096877553470457817212968149577898080538162019213502221210606016248379240323068851987034914686958637129252223113032047728869132089455976095246679858408827628391375481894998132111140242633190324743298150678348749228327309960078924104698927751406147143010087481085289112602056210929929190900126079589505421091015012343067033753206862229211215752997116185417941319638858887322273934323335195499774299401150569587446916086182753942353039486489049904685923583127996411632893531513565757760891464924414856816678047382427838466501420851239978900138811444742505294015422570915023557228702269574290372438768520434674285800106236876425595051418026264361903298448104946085070022091893486123639100123486021612883780157011108547361530327596779087690887401875336093850204919761250916170510537869462822112282272638978842286666363883354506236585346651427445896663811435721334738899882647186598169822160362602617829209829772723245608012148172246059771473216048001522784397290253998989803845710708480962990177005074055960662218148777115374933803009282884338154164052501640378464843383448010946389514444670444521400189599091191130095605558212211745608212551942056475172043740990948863687239248359384330389986833561470583809865278095003090745043115616480682467082958432491299171209124936509780575096835867618012358856184994731582277936688934954413665115461793214517823109205875423451841323702939246783128228082161986968070060741027195884868890348926043765040648264505413780071528165738250940885601206133095948298730849959277943330383042455015982588433514673688493897456281987643070159877345755477995481498901672190306418871417070670667535672780118920790540798552971834038680188882840035279323272069776927397439540150724565817093983753749150676732462852221698056) (instOfNatNat (nat_lit 104543273450950851664793111503651644524396203459822092942819738263137758437098219318304231381625649236877938197228409762229791758842598293361422988504898343418790324575002541722463149884700682218831003937360472091043724509187669143895445078573180090956186927017794847271376756336147705112540559028422292798677198552421594907789772490951532271927549439490431659858668468736557836283343612571216766021748999086956843550913614349949347548249201474239320399304687648399670032547491684451919515437614397972671612362447634853619536168929030762480147329879282132903969968264428446683502429458076214027498587510991916237060318716844279024088487464141184186607857363269896561616071579389135459736077039901228051723814777883576366085244706291944624598681933031751809469644195601496373203563610896378907909141499182819510364361527237137404034234380670354822074670983932961059330875965440738600111201569212751094241113402549725083806497934089153899443040571114097123276951102140313754492808288381658672459194561716573135832108328971776153215790661243668408966373644351005163324725662714882290237059636884228810873394487445369829912527004326146618979959178163214616766274978527367193377616905803834930944993591239457373120765785719807154842777374043590893147712465481233293012323891281566543889246196424236704968105724424766176342942015380239706360768100136944612220170107162131894755372776614964412448330328202345467074744568013453968159288709379250424378374440261222218735419306091942542871345590587100087061951441935309795006071328396174077298503044449821969495462826361289536066688968288986079517950527158502942788915326739824066069794809468096877553470457817212968149577898080538162019213502221210606016248379240323068851987034914686958637129252223113032047728869132089455976095246679858408827628391375481894998132111140242633190324743298150678348749228327309960078924104698927751406147143010087481085289112602056210929929190900126079589505421091015012343067033753206862229211215752997116185417941319638858887322273934323335195499774299401150569587446916086182753942353039486489049904685923583127996411632893531513565757760891464924414856816678047382427838466501420851239978900138811444742505294015422570915023557228702269574290372438768520434674285800106236876425595051418026264361903298448104946085070022091893486123639100123486021612883780157011108547361530327596779087690887401875336093850204919761250916170510537869462822112282272638978842286666363883354506236585346651427445896663811435721334738899882647186598169822160362602617829209829772723245608012148172246059771473216048001522784397290253998989803845710708480962990177005074055960662218148777115374933803009282884338154164052501640378464843383448010946389514444670444521400189599091191130095605558212211745608212551942056475172043740990948863687239248359384330389986833561470583809865278095003090745043115616480682467082958432491299171209124936509780575096835867618012358856184994731582277936688934954413665115461793214517823109205875423451841323702939246783128228082161986968070060741027195884868890348926043765040648264505413780071528165738250940885601206133095948298730849959277943330383042455015982588433514673688493897456281987643070159877345755477995481498901672190306418871417070670667535672780118920790540798552971834038680188882840035279323272069776927397439540150724565817093983753749150676732462852221698056)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece629_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece629_q852_oai
