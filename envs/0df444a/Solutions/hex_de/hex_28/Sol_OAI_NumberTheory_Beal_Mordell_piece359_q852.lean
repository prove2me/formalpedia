-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece359_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:50.635145+00:00
-- url     : https://prove2.me/submissions/8ea41d94-706e-429b-9fec-bb7f0048ceac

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
private theorem piece359_q852_oai : Chunk 11608396200 11611045656 :=
  certify 0xbfffb3fffa7b162b7eb404d3f110d24067a8b31d9325f19edad6681b4e88c940e981f3c7bc9036cd9137149ef8fc74192068111795967c24f92f1401204407162cbb6e6ab8e06bbdcebc232475fcef140e75c3808e7ca430562281d996830627957e04c102d8b487f306c7dce28202a6a0f087ba9e3e46f9cb026279ea2b2ee78a6f82048b3f9103c775266af4700e57ab6d1844b6e9d806ab2ee80720a0b2ec02fe8707fd5f8d8c4aa8e0526bd63a08c80b086b1405b81958a97064b9b8f2f22bb6014241218fac83cb6ffd7ff15073b46d5a409e58089c80746f757406599f2c0d12e9e16ff31bc6ddfbda85a48f075735bf011ea1860a3e6ce0adf59c1aa06a3f876ffc318c3b3e1f276eed3e83a872281f73418d7a9897c90c1032c9c4ec9e758884085e5e47d6872db0ba41ead9a9d109196505dc435861ba5813a5acf0d42e6bb332a5b20c6736a2018e280516815772e52f4dc0b49bbd39394d4bc496280d70390c7acc58dabd03478ee84bff3f893b8a76a0c69ad9da2b135ca9ada31a96142bebc9cc49731bfb4faa021c595337d520b2e2001d5fffcb9faa48ecf14a72328b65810d3f52257ae3d0a86249000d34eb6a2c5b5bca9992035a582c0abb0e0630f44b00a7f06b35cd599e40be38189a4f5c57e084f9a0f1c00a0858e15dc22bbbd88e04be87a803a3d5248fcb240c2483948b1a2ec550c8e03e7a2df07b58fe6d49140e4be47aa87fc77703628072384b07c1f92cee34503b8cf0e8924c4f147a0303fabcd5eb91998dc300f28f47a910df9d08a1805a89ef27d4a49c10fc00278bc15f63ed417607b3829c5ec595510bf009f181aa4eac62bc1f80d9117b829ef3fc334f1c0c05c205ada2f490235b26813cf8d6e0e0c3fbe8c45023747da0d895a5087a0428c0646a7252648c884b03cf27643169ea4a37a0389a6e8a2c1a123e82470369ebcfdccbec62016c94e4b3e4886cbb03735a4b2f8d7835f56180b7fa6dbcbd92ff1e3fe0935c07f51487cd4a5e6dc7aad70d7c5f24b507890c0e7c7eb8b8bc077783b6e680d13f7352c333e6cc10c0ca4af5e8d9a8aca92081e524ff752b0a18dc05269e3b2c9bb03c743849e048d029659f2e8c3ad57dd2606ec5413ee3a268051e7b2083e75e888c1016e440a1113948f7eaeaca981bfcf67c521d92cbd48ae830bdee19084d2c99e061ebbbbe43d52ed75075f1cc617441c1f813b8753ab1da8a420fc048d02df83efd0a1f2c2481831149814a0ab207bd6529a7f4b49cbb496016ccdcc9f1206bf9d9140c3e53ef1539ae4cb1ab93612ec632fe2e91bc3925661f12cb569fe3c1a03c8e9371dd0caa00908220f06af178e3fe28d9986d2e9834c70c5ca76bf6cfe3922509312f34a12ceef8ed03cd2d9c84af29819beb2b4daa48bb731982908f9a100000228120f5c2be22c00003d03e9843b614bbf85cc8000a3014f23c19d8cdd87732000288185be3f6c8000bb7d3735450f09ab73aea28197c0243c5f8f698e83a5d0753ad58b2419c7aea3eccafb88488aacc359e5f0054c0212a9121fdededa7053188411ba37da50791c0faa31d7633eec650c0c49c0921274ebe2dbb64f454a17017c625338774f0b53129803a811a9d8e238cb9eb9f677139d51f99886481c781adb6e0d0a0dc0e0454888070e514299791ce3d568eba7cb070355a201dad16d47f72d8d38cb621abfd0dcbccdb879604c96619a47122388bf00959c374b7a1de0729b258069d07d814cdf6152c10358661174ef780eb8f595a03fe566e1d042b67d4122693c1edd2e9f39306fa68e04494a71925167b2fa001d1fffc250167e995835b3e831258155400fbef507416b4032c07f52af1a8fe5401aa92480325e44473ab4510a9c5021a77d1fe3a3d7ea7d63807cc3ed34f4d48fde291c02459ce240645f44460807d6bb188ce7785c830c0800738003d7fffc7fff780003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11608396200) (instOfNatNat (nat_lit 11608396200))) (@OfNat.ofNat Nat (nat_lit 11611045656) (instOfNatNat (nat_lit 11611045656))) (@OfNat.ofNat Nat (nat_lit 1106547186054587685770270182113842232513047722713068599524078094486829521442799865372067869718926265040945259284439506781188607153940959855789667257121135155319921334603740734022237916038990812092157197700892581672102098071404947515561622708515888046543518654526570899924602488559880800549344143918208343366582337094891707977527920274976849222402485630566772776084076836549938610059603108068505549427319416169251318452101035749945036587786924271328106525999122797673581363234180334643364189547076502559789031374152519412151463576039890183273075642664607424641776103000080216797946173641621471927060614426384371027372722669814194025797522003657075404329599209814712699163927168648969974037435927528105102510820123799367897040204285023377235007557334667140845075636696688362052190292801927481632605371247430639064682558889553169876356771706598996884121763602691570401819682285882698003594576509741755879257792453955523120682835678059265753945405477890866957091197537915323770685401457705725566462367488084890635936001068508628359743575849261598680292175236600088701163783319670959641370377074877901770194893451325747577753567487750472434170762075131239494731780766518153793387009389557457115597715302610906499541284581675669078255958590247886526189244525281010274464765537916538874338206519429117538706042582389654013181995621143628457690658745025124858264971503870205934513248504306327519743488097990328027585214564082402559290307582202664392548119264191725063307890989883088975478716715987029629385841536602990330219567918920722180103990206879284496696523270588558556105575528807065466902265116033537957343378145877927067507454653952616020352695657000048152667902821732147909696549730773515639171717745548387995902851520413700520848369300576899323483140596680016010207297041396383880171783821494781326883483083973317882673650332837268834774733151881026718698561772853634273724809803107866321468006493557989462944846487735170047924335960804558877527896745340303398885965811492010108843717137941939446470139769378712546408805178001224109235235394744602366134212117295128774937907681665530581565250352542853348929454201466590862056246618189486722417597111138793493580686958999723709761945300989668792875954046549635373381964715484254764118140300054364664180376945875760812199395301106532018723124253610118999664189638539086317938337281228238163908566388300450588692912548493566485736467302968647586893600521716807122599218312342552786056469904624323960668642390000899307314145710863809971054044365615998296625582653007320696441457921806436458216772396808653641703429547946866681016886068112543916216981600411802898981469453510720135787961569121343756063693789493663145010255548532880086334281034574315793465582509729300005041683864272769605098616569537833862186814441522168400944606422259161720960088737749310422282826560574240812544067418196640813878344997889349212915351254171488203137530935055810052031362317291568396041400745821617707017235743733033666179931007240711664493121562328200088962912915054164965572466804890474228752655126265817751639566552010975862150355275212068366758944711895433734931424454937843549477550587802040170658587846667178792087761251071614546913546541746402902708179708786876964877305393870802910248081566768088434802925715782803458944801508427156972390968641141508896657327376600430230253881778823051631184919793418738293791293088480856873223356905160706) (instOfNatNat (nat_lit 1106547186054587685770270182113842232513047722713068599524078094486829521442799865372067869718926265040945259284439506781188607153940959855789667257121135155319921334603740734022237916038990812092157197700892581672102098071404947515561622708515888046543518654526570899924602488559880800549344143918208343366582337094891707977527920274976849222402485630566772776084076836549938610059603108068505549427319416169251318452101035749945036587786924271328106525999122797673581363234180334643364189547076502559789031374152519412151463576039890183273075642664607424641776103000080216797946173641621471927060614426384371027372722669814194025797522003657075404329599209814712699163927168648969974037435927528105102510820123799367897040204285023377235007557334667140845075636696688362052190292801927481632605371247430639064682558889553169876356771706598996884121763602691570401819682285882698003594576509741755879257792453955523120682835678059265753945405477890866957091197537915323770685401457705725566462367488084890635936001068508628359743575849261598680292175236600088701163783319670959641370377074877901770194893451325747577753567487750472434170762075131239494731780766518153793387009389557457115597715302610906499541284581675669078255958590247886526189244525281010274464765537916538874338206519429117538706042582389654013181995621143628457690658745025124858264971503870205934513248504306327519743488097990328027585214564082402559290307582202664392548119264191725063307890989883088975478716715987029629385841536602990330219567918920722180103990206879284496696523270588558556105575528807065466902265116033537957343378145877927067507454653952616020352695657000048152667902821732147909696549730773515639171717745548387995902851520413700520848369300576899323483140596680016010207297041396383880171783821494781326883483083973317882673650332837268834774733151881026718698561772853634273724809803107866321468006493557989462944846487735170047924335960804558877527896745340303398885965811492010108843717137941939446470139769378712546408805178001224109235235394744602366134212117295128774937907681665530581565250352542853348929454201466590862056246618189486722417597111138793493580686958999723709761945300989668792875954046549635373381964715484254764118140300054364664180376945875760812199395301106532018723124253610118999664189638539086317938337281228238163908566388300450588692912548493566485736467302968647586893600521716807122599218312342552786056469904624323960668642390000899307314145710863809971054044365615998296625582653007320696441457921806436458216772396808653641703429547946866681016886068112543916216981600411802898981469453510720135787961569121343756063693789493663145010255548532880086334281034574315793465582509729300005041683864272769605098616569537833862186814441522168400944606422259161720960088737749310422282826560574240812544067418196640813878344997889349212915351254171488203137530935055810052031362317291568396041400745821617707017235743733033666179931007240711664493121562328200088962912915054164965572466804890474228752655126265817751639566552010975862150355275212068366758944711895433734931424454937843549477550587802040170658587846667178792087761251071614546913546541746402902708179708786876964877305393870802910248081566768088434802925715782803458944801508427156972390968641141508896657327376600430230253881778823051631184919793418738293791293088480856873223356905160706)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece359_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece359_q852_oai
