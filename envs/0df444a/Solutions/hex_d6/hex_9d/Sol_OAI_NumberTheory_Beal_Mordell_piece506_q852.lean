-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece506_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:01.101614+00:00
-- url     : https://prove2.me/submissions/d7034f4d-e92e-4efa-af47-4d3f9fbf3e8d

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
private theorem piece506_q852_oai : Chunk 22849337952 22854742632 :=
  certify 0x73c4573c3f103767fa06581cf3d7b158be9d9eec0c8bc044f0d971b9be8b94509e43b54d889a45cde1fa8e6bf73cd013af7f0cc71a201cae23e7a1b06c393f84ebc318c0140c3d5e681e4a9c2e608e997c45d2cb543e9a233e46b193cfa09292d880a904142118bb3d30aeb9d900924a3e38068c569ebffffbfffc9c479a52820e8cd095f4b01b04908d8c8f71159ece581e4d21308e53d373470c0e1e5420feb240a1f7e014d40f66fd590bd335c700d36ae2db9e61445961807c58897e4544f0938c503a89d2253a2ba02cfaf9200d2ca8dd6c41ce95b792409fe5be377edc8cf49860493642f2c6d42fa947c703dc8ce5728056f80bd8a00c1ede88c09eaaa4fc3035ed7b5960fe384c9d63818e31e3d9c90c7c861c501d9bdc06bed5b679b6181a38e12276d0395b7c1037e50f28f1e75b3396181c3964346b456f350362c02b5927990fc7a00c0898bf668a1d82f40a7d11ff427d4463240d9604202a19c20960245b0409a7aa8eb133a8f708fe668010ab1562e4760728fb1c0940768f84c0916607def80de771be3670b0cb031ea3a36516eb4411f819fb647c559328fb9039c548dcf6368635eee3806ea26b53fdb3fb503b886e8e42b1f25d178a02412f79f8c6cb85bb38990d70063fe278ef92225b7f78785d4df704ac9070c02a8afa39517cc043caf9cea81b899393a133759eebe246abb26c0163852802f9e012dd6023a95ef3223430382c7fbb497df12bdf806c9f597618e73b500b9bef4714ecb0de60539a06de4b2a886d93b2eceb24c83e30961ce3c319a06d5c13c3e4d1f22376ac113664cb476f78f839d9dbffe2568f10ea547288b87da0f630d900baabb3a5a041269f6050a3fe1de918f807f240e60f5f455e0ee79d7e06c6bf02f7d57ce17f180eb57723163759182aa047021dd69474333ff3707e9a3cfe275c0552a7ffccdbddda7b483606b1738e7ae1f45031462cb84293ec8b4e181f8dbe816a32caf7c1317cd58098299dbdd47088237d4df440d207c39a1231d8799e71e698c7dc4c2ec0c65bb825f159c7a57a52fa424e49b509b41656927edbeb3cf88ad985a21e26a5179e07b2c930c3ef045b6f88da35405a3dff989e1803098b3ed9806957bd03930d07365e647ff25e0e7260e570e20586369422aebec313bd256971bb95061f71dae06bd0371402159ad3da56557fb50ad1f506081b0992c387f8a8c6da12cd01ea078b865198cdc414dd0336aa5be9bfbe68cdf94cd500f92c06a6ecf48b71f720ccfeba1b9ec408003c7fff8d99a557c6c12aab2e8607e0ff823e8903bcd3f03b856b839480a67313a380438d61a52130c17add1c03a37612d53de141ce68e00392582b3980b55145140efa009277a45ceb1b860150309b6c3ea2cd96c302faf5bc3fe3a409bc8201ef402470ab3922fbf02cb86e0e633e59cd5f809696ebce533c83d3d0230a5e0ece25facf69238127ee4b9b5f5075b903ae201de84e72fed050ad27b33d48a77af808de8e5fd81a91755c770f86657f5d410a6b81fa80f26198436adbf444e046a6bcfab38e081b85a588c0a220dec1d3fbd58fde0b012642555c89d30d498342466a8a1d4eb2288dd5034a1ebce0224cfc71ee610d5094ad050443947035caa0f80c1e7d8c576381bcf317c43c3891139c50002c84be3e409d3dd8100078fffef38017d1b1ead691bb8d2c03ca8481e0d4ed928fae481b0ea2fc670df065b84490232ec76ff9b6fb24a95e581f1adc870f5a1294f671c0f48ca4c3d923b9ba7e066c96500ae2e469632c700b4bfa22e60075fd10e920720a1d321f46f839cf14005c63527f3f2ff63fd8e0757d259b7eba85051b140b30be89b99cc66fc488e067bc1e71fab7e5216c302a2cccec2d9537073b8a046dc413bf6dde2913f035f4499a29bfdb1ad8201468633c9e0809a9bf0253a21a834fe2b8918206c94b8205670ac76f040f2d1a52d0f56e3277f826819d0500b31fd7aadc04bf2539cdf0d963960805ebaf67178ab01b90382109cf5c7eaa4d118a04e7dc2d5a8652257eb1401ed06b350dc2d76e014db6bc19b2b6aba831403bdf96a61f79c9a8069ef4e5f604451fd30c0c2323fd0bac1193416126c2f79bebf94c57e067bfc65b4dca52aea47f2be2bc814bab81ca3c3d6e1d316cbe8003c800077fffb7fff680003800018000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22849337952) (instOfNatNat (nat_lit 22849337952))) (@OfNat.ofNat Nat (nat_lit 22854742632) (instOfNatNat (nat_lit 22854742632))) (@OfNat.ofNat Nat (nat_lit 49341301960513856152669662578176034524377662372460968040456888686845107750863409628525146233979152056468848811182908599885534078014110005608158150972810037121199028013421421539846154629565683559054374072731525810477492906454043260560485558675691962836092071423169399574026106860322689518788693088598903916861343750275192885959943550189370763270146033685668549289531276429839046230779502309895288678703992949935825928729373534061965408087215107057891028269528796046474500400807960080464908152792939854470365828136133587522598347484168647630683428920229464112454473083244134299415505389048760290841794693992824134883040659630212470826277526416304752550335241804551210275833346231728071820899167311368594367348900849433475912727841713556120279105807003779351811739579110379349898114284119367732501919177120391625678379940978935909675008688650100820988890240719824350284318586233396386751276095765356890878082424872196402022523482517353932241375471389215481652245117331274618355578210713781550823645117898509043325315042837295282279161812522330415894738711437314803374080177799377725807079139327449910245913626944354128580069422369628279454596659775433350466344070465368939263375941659388472275688214168041673137957651363494477748081356822166672082172771549200462280637882808132803490535967587452292460987564744766363893104022920932884232445070863107349695374249873962136088526076560391737493163214868610935551547570077951912479340044065774524320092691224964482613051163571259277634482909910289597282542176387560179555737902752569108190273396957656572546446435785970125258901728992081613061321134748209572263600089027433137494910997758811489572598675076998975904695085369188713273096518556234938806747261173634609244718757184618751573355958747354263767413358319053198694685644185016218664206241511437395695729379071670546113104499840043580818829303946748374683130213893126828258140933297573978726635795623374893268134550265514832798530300000828089985637656228838434799559628359225223231694135492830475408908501480620460898995987894510846879194147853360212510758127302537571965994387156843600135959949082298787964551871153515194273217622196890729507352729382471894736570264072767364021220284257920369340382461219018487169238465802457754359396840147767545193046295258293300559141440835857090307985066569927089774188500796831916350654132620250931137550635036434904922550865928419901124456706874746518555371990726229185997925462350364059355173785969808913090942388215762545224096264578341827831184042664575021565378649155956150518191182584933221082354250853437394441935346737057017256970363192357598642029509766921337497696861016096823684947685775166874175668034958922582237869964636413739972443985628419559042603882750980616711947838571635303355603932408460629507098631884668572145060200877165930454283666560144751960806556274280585108773706993765324000846814931760800142327150533705356312445132666854247472691855397082526233873789419534685001964046450702545577803696743603459238895254845891436933171122935245936273323772379848704146578116400380977824563677102188057239769763467034910967175555736242280691757500371547336535227014081517403194774158367849706203258554456461286306084247627915443885453194639077279598311422235737159095790414264913109769779354437942735161714404292867063861012945308953816699879581028008892816069613974318113589986943233155909684848448406556430078736076925324317487833612649558277669262371743120605994402374948261727309626968000775422716554443938112728549512654371941332385302472136656183603712337566539660416993642722520852218918542269759849580516761529311563092410547909298498706340910090101974747430165251808504225831838030042048779424443148592545410359220643903358545108656672265583717360946594330922308502109603690653450502149) (instOfNatNat (nat_lit 49341301960513856152669662578176034524377662372460968040456888686845107750863409628525146233979152056468848811182908599885534078014110005608158150972810037121199028013421421539846154629565683559054374072731525810477492906454043260560485558675691962836092071423169399574026106860322689518788693088598903916861343750275192885959943550189370763270146033685668549289531276429839046230779502309895288678703992949935825928729373534061965408087215107057891028269528796046474500400807960080464908152792939854470365828136133587522598347484168647630683428920229464112454473083244134299415505389048760290841794693992824134883040659630212470826277526416304752550335241804551210275833346231728071820899167311368594367348900849433475912727841713556120279105807003779351811739579110379349898114284119367732501919177120391625678379940978935909675008688650100820988890240719824350284318586233396386751276095765356890878082424872196402022523482517353932241375471389215481652245117331274618355578210713781550823645117898509043325315042837295282279161812522330415894738711437314803374080177799377725807079139327449910245913626944354128580069422369628279454596659775433350466344070465368939263375941659388472275688214168041673137957651363494477748081356822166672082172771549200462280637882808132803490535967587452292460987564744766363893104022920932884232445070863107349695374249873962136088526076560391737493163214868610935551547570077951912479340044065774524320092691224964482613051163571259277634482909910289597282542176387560179555737902752569108190273396957656572546446435785970125258901728992081613061321134748209572263600089027433137494910997758811489572598675076998975904695085369188713273096518556234938806747261173634609244718757184618751573355958747354263767413358319053198694685644185016218664206241511437395695729379071670546113104499840043580818829303946748374683130213893126828258140933297573978726635795623374893268134550265514832798530300000828089985637656228838434799559628359225223231694135492830475408908501480620460898995987894510846879194147853360212510758127302537571965994387156843600135959949082298787964551871153515194273217622196890729507352729382471894736570264072767364021220284257920369340382461219018487169238465802457754359396840147767545193046295258293300559141440835857090307985066569927089774188500796831916350654132620250931137550635036434904922550865928419901124456706874746518555371990726229185997925462350364059355173785969808913090942388215762545224096264578341827831184042664575021565378649155956150518191182584933221082354250853437394441935346737057017256970363192357598642029509766921337497696861016096823684947685775166874175668034958922582237869964636413739972443985628419559042603882750980616711947838571635303355603932408460629507098631884668572145060200877165930454283666560144751960806556274280585108773706993765324000846814931760800142327150533705356312445132666854247472691855397082526233873789419534685001964046450702545577803696743603459238895254845891436933171122935245936273323772379848704146578116400380977824563677102188057239769763467034910967175555736242280691757500371547336535227014081517403194774158367849706203258554456461286306084247627915443885453194639077279598311422235737159095790414264913109769779354437942735161714404292867063861012945308953816699879581028008892816069613974318113589986943233155909684848448406556430078736076925324317487833612649558277669262371743120605994402374948261727309626968000775422716554443938112728549512654371941332385302472136656183603712337566539660416993642722520852218918542269759849580516761529311563092410547909298498706340910090101974747430165251808504225831838030042048779424443148592545410359220643903358545108656672265583717360946594330922308502109603690653450502149)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece506_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece506_q852_oai
