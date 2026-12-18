-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece400_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:39:01.05685+00:00
-- url     : https://prove2.me/submissions/f8b43ca2-db0c-485b-bc27-4dc47ffb6a78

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
private theorem piece400_q852_oai : Chunk 15218860104 15221330460 :=
  certify 0x97d8da94a7f9214370c703819fcf9948eb0f875e38067ca5f2b7b3d7f3e24501a65e1029e0187ecf58a05e4ca720ecb01aa6f40835e801c975c5a0896280d50be9d66236e894f0c07b5cea612c2d412a786051d58c446a1ecc083040202ee4162e04ce03c2e960401756b97046c7aa504060603030241a30f9c0bee3d7206240eec5bccbb11b903240d0d89d598cbfa1fde8103729a3cf875f8578dc9007919d3899d99c407a06dce6818df4a159bb02664bf0127dbd051758a064492660a032153288c7010f52e270fc0ba27202df4160597b9a8829c30044686d50872b97984956deb80b7c7729d2aa4ee38f6de784fad9bfab5cc1f9201dc5b209888c9e670654ed3009615d92b4a8215b79d801cd79caf6e49eb732c0221753882912153e608198af3f496011792afc02a968e9d411c586ae8c0da6062c5f499b784ab2ebef47e12f01b069188e380735f55129128fb6bd00bae9cfb6d6526c3bcb258018233c190af7b0dd0f9c1397e84a3d6568a07e2c62acc55581ebb00cd9ac5dcaf5bf24588dee980ac7671a5bd2fb0e06b07e9406bce7e8f6a09a01a2d9c5432924e1b3b140d2d9540e746066181be880160ba0ec3002917bef41c7c174df822e98029e8279416cde6dbf19e0c0a44dc8f0557e01c58c646fd10ced0ebc3344092972e9779d7e5a78679b62bae11f5e5c556cd016c9036c0f4e3d0c861803a336d199f3528b2dc599f6dd03065f988b44eba95d7e72b3d5311a7e47ed70c0e5b9a4088777965b9ce89dcb5534a3134efb340394aa162323557e68116b5581d095af17cb0284f942a41d853917a00c44ade89888c3da90efed300305f1e89db2d9971f037992179b148287f6cbf4402036427d854da83b24283a8a37a919b8cb0080d909f6153624aee71d5b6aa8c417cf4d01565c88cee493526182380446609e192628f39328bc1d903cdbc97454010969d95fdd39be3892b86986bb4408c1d03d164796680a0eb079042b31848facd00e0002f6d9a8cad3f18a0008f968e362c84845a43d21640371239d271577f6dd93cb494e3345c5750314f44041ff27a29f416650009500005000c700004bd949866e52677f60172c0ddadff1c3e479f571db9607524fd421371f358bab2401f4aa618da20f9035da480c7774823fda86dd2f212c08a0c8555e5aa2a12ace4809eca446920477911ec500ee25a16265c0a4ddad920130abeca08041042ffc701c670d5554a076e515e6580fdc24d7d9c2dd44b9a72c06e0e5065cb97e823238e07e823024cf16497a44c7015d4782488f084640e180502fd6e73b6b10879c5027c53543be4d47922e181ef360428819a4241cb1c09bd78b9fec482ea76d8e0137d67a4461ffa4dbb140b1f07f7e9bfe5888688e0152a9cd92473c4564f14066040efd9767a0f84e280c2ec30bf2916e1c75c5032e68c9c30bd5d65178a05e8a740491b3b2020c301b295ad79a08c365b82018d0d1fd86791b39fc300e6e0275da362b2e4f8a019bf424939a6986d2c3012dfb2b11bb61032aa18008af0e6cd420821bc101f34da7b99bb03058e180cb068e449edc3bcfc10177b9e1648318e40361801d538bb956e73226fc077ec8484fd82a95e4db19e004cedb64fecc4d083f00922a3322b870bdb8111515419e28bee28092cd029c03a5579fdca457a005d136764dc53bf7bf01527ec36a399cfefac5a581deb2b6e86976cc5bd00fd04c2191b6435498200a5f3951643a3e42f4070de4f929003a66a2628048c71a8babbdb2dc036d3584a18d05629e80693732fa451f3d0c26c903b6affe4745d6035d81d50071e88afc3d82fc033c04b1ba336531b8349ad7b60322ebdbf99d4d3f3afca6d60b145f551db81325a912a44e156b6b0c0800628001b800058000180002800008000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15218860104) (instOfNatNat (nat_lit 15218860104))) (@OfNat.ofNat Nat (nat_lit 15221330460) (instOfNatNat (nat_lit 15221330460))) (@OfNat.ofNat Nat (nat_lit 1678182268300511338160032667072438602474920771580548834146471146355423270964582338583419327054618626853580819465345834736975321867782789972470030177897587085878710203181550594642678265384587643584288767290331606542034642541291865025860400218403428331683785016524607626894002367237975977165434397889478906000562791478241530110518724224313108702411139018338885334994324777811344993897978802317915330045392542075091982376277203285086327946251025846746588046667448404863782102540021423063157284826913653537712577311899736828131611143674659247998355287335162476044683030299101892386195248838973245007477860614628132872360836840702645349470591912118928110035598085366617109439606935335178581306832899314355428743408040339862941073039519485856887796792792773995921433805718228993827043786526304484878168449303850452786060676420222262512987403834170575417361729454834883667236929397586390897065030175070400830153446822004082991319940710886695560938021092698351574568180849732512715568831865532358831241217257449936665530264400730118114125656034184634248703571921015130676362105870408393191456135280005359102445459940460851522441097817640234027031857516815984199498268407215534398250011525931982476151627322062367270226362188747439543865430048152833087808726203331266081339466134750600939527809874046148426214635451166632993836510679464966865107058552938028674940752337405914733408627330561045331679015226664644197787510279392808895906810061761087477553809895704730639801164613835994951568003898491633564194129371941872901425483246032636318346637426671926848990525901960887756714175384878286672249998996720731046228609197834796028086688779824127406744210673101404679684465311404869622986592259144510426202259537422609057870524218623081389164621542483508338324253380638353344132514574522525203632395797232822381061890827221504122966380091584887269306719804850136857802786903489907069205497971324222990567449534932955287618857483426927720571873552173088293557960146066693507567116344991637517843356797278817667739519756493289422052715182005468938437365581983679111586097850015376833644507423553298975503913423819333551032277834007952991883691581075033066396691500641795116343873199757951268802797180004845851120029448652390656247628123105991733776941508325272260564763220330735953411180386779659687803312935176407955525788485451847073971280959700205586391242680428633191256823913352578743551071223379049522003521609254566276076325084359954470097892045806698000099550026461249874745267831014007062665742407418672398043490955415698455212090864692174322494801034220482862652230538685247566951130071133198328223250170482655226578282416882809106539888728817594263603151506343433072550756843521604140374772351335610911820066223727227452921435660903948171587467066414177875368600121701728338283541447640627133853715633750956797440065919721353264554213197391860245526125561404739780194334312611542873314597982682396606321156019024278598178784846583443273288723462500277972737199688264616552548395800001338072181896084609234879125083697997326325292038488630920163641155092771710760693550729909041250061313381232571262396410279393306617379599979859758649966076711840716587271409172180742420498091952116722097367686034515988909323463838463746667806166381884631639035275282763393548598193088724444252720057548803) (instOfNatNat (nat_lit 1678182268300511338160032667072438602474920771580548834146471146355423270964582338583419327054618626853580819465345834736975321867782789972470030177897587085878710203181550594642678265384587643584288767290331606542034642541291865025860400218403428331683785016524607626894002367237975977165434397889478906000562791478241530110518724224313108702411139018338885334994324777811344993897978802317915330045392542075091982376277203285086327946251025846746588046667448404863782102540021423063157284826913653537712577311899736828131611143674659247998355287335162476044683030299101892386195248838973245007477860614628132872360836840702645349470591912118928110035598085366617109439606935335178581306832899314355428743408040339862941073039519485856887796792792773995921433805718228993827043786526304484878168449303850452786060676420222262512987403834170575417361729454834883667236929397586390897065030175070400830153446822004082991319940710886695560938021092698351574568180849732512715568831865532358831241217257449936665530264400730118114125656034184634248703571921015130676362105870408393191456135280005359102445459940460851522441097817640234027031857516815984199498268407215534398250011525931982476151627322062367270226362188747439543865430048152833087808726203331266081339466134750600939527809874046148426214635451166632993836510679464966865107058552938028674940752337405914733408627330561045331679015226664644197787510279392808895906810061761087477553809895704730639801164613835994951568003898491633564194129371941872901425483246032636318346637426671926848990525901960887756714175384878286672249998996720731046228609197834796028086688779824127406744210673101404679684465311404869622986592259144510426202259537422609057870524218623081389164621542483508338324253380638353344132514574522525203632395797232822381061890827221504122966380091584887269306719804850136857802786903489907069205497971324222990567449534932955287618857483426927720571873552173088293557960146066693507567116344991637517843356797278817667739519756493289422052715182005468938437365581983679111586097850015376833644507423553298975503913423819333551032277834007952991883691581075033066396691500641795116343873199757951268802797180004845851120029448652390656247628123105991733776941508325272260564763220330735953411180386779659687803312935176407955525788485451847073971280959700205586391242680428633191256823913352578743551071223379049522003521609254566276076325084359954470097892045806698000099550026461249874745267831014007062665742407418672398043490955415698455212090864692174322494801034220482862652230538685247566951130071133198328223250170482655226578282416882809106539888728817594263603151506343433072550756843521604140374772351335610911820066223727227452921435660903948171587467066414177875368600121701728338283541447640627133853715633750956797440065919721353264554213197391860245526125561404739780194334312611542873314597982682396606321156019024278598178784846583443273288723462500277972737199688264616552548395800001338072181896084609234879125083697997326325292038488630920163641155092771710760693550729909041250061313381232571262396410279393306617379599979859758649966076711840716587271409172180742420498091952116722097367686034515988909323463838463746667806166381884631639035275282763393548598193088724444252720057548803)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece400_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece400_q852_oai
