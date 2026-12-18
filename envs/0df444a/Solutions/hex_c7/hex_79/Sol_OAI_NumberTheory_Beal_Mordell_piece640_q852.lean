-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece640_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:36.873966+00:00
-- url     : https://prove2.me/submissions/2e6e0870-ace1-4fd8-8178-2a833a317eba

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
private theorem piece640_q852_oai : Chunk 34534989576 34556650276 :=
  certify 0x11bf05b3e60c97d1ab4e481a85d0fe967c128cd771c0871535a160efce5c286055ddf901c1799c433f025e32ba774606acfa82061d974be60fac8a483140d3f2747266f598232e2805e67f42e533124dc00ba099d852f80c32a20368807e4b72f0e7812d6ebe35985c23a1499824fcb969ae06153c94652813813af8a97345a3908a9aa855e58098040e569f0b85ebd00c95c9cd902663c5e6e5e7818d5da451b4a4d34ea0007dfffefc9ffaff2d14c5d47f3920373030cb3fa1fbe6ccc701946d1b3fafc764f63e3817b7a789d5a93993484c900cf2a07a5060c6525259201c51011a6d9cce65817240eb17a6ac60c7eee7022807540acf4a16f0f70db1c0413fa19ae33c82b0e08034439f209b97954610c05f5b47a2c6db78196080f6e982badb5e6b9cb74902572e9f252e961697a062136fd2610d50f25c30010e1cc2be480d4b668a073a2fb45343a7c0524b240323194ceb70fdccd60801143ccfe1efef7f29346b4c06278fdfb6298d8770004affff267a00e590eae2b187f72c07073078ffad53fc9a58e070be03d77b9de4726bc700c240f01c9de7428ad8a029d5a4c0a6a99c36f40cb4e2795ad7efbe7a48960400123fffbf2dbfcf9010c7b6f1fb24092002c8ef2d886f46081e1cf014dcc3d16f04c5026a4e9a79841726dd807ad41bc208020e7570c0350e41c22a6033fdc6281219b2001ce19f3e810c049e2390a65687f3e98601e1d5e9b277ff4b37c30045d7167486086985f80c0d3404d2b36f50afc02a5c04098b2c7daae080ec801630d3c672dc0339ce55534492d540cf9607d771dd696d91c2e40800237fff63147ffbff488936c37b96061d88031f193f9cd3f1403eadf699a120109ca0807498524ba332114ed71c0d8d1c4cf620b84b19b8e06d067b2eb4028349db1400b48e300fcafa5dc81a9ea14ac979b823bd03a997bd7ad8ed7572072345e76d202996bb03361667e9eb6b0fd0da3806b09f4b584e4bba3d0200089fffd31cd65243b2e0271bb459a01fe040d1b0c7c65f2f1409a88f4efec94e5e98c648013d35ff2bb038209d31c0c2c4be9f519ea6223d19606cf78fdb643322d6f40d986655ee6597c01618e036ff85eda6f26aeaf40d3fd8283a34ab556ea2819538746eac324c7c30c0c3ee186b06145cb4d22668085c8fe65b556d694311c01709b7933cfb16d2f029607e1670c293fd269dbf0087880f097a5216a0747853e4d48af54e401ad7eca9876d2218e081e09aee9d024c38bbd0374aca9a643e2817fe638052adc2a5a600e312c103799b5ffc28c4e7fdf807f4e2b0c3f85a81bd01a920f21a3ad2c85d8174811cfae62c7fb9025dcebda7e90b98572de581f62e12ce043a7c7bd011b0df5e472c5c8db7638117ef41765ac94f4bd0076f3b34af419c21295a580a633a2864096729bd0200089fffca6ea520df3dbacdfd95258062a193dfc67f2e36bb1c0f97d61b4b2067407022802caaf923a77306ff851c0dd3f1d68994c946760818e653b5e729403d6fc025c1b1e0db2f55a812bf80d011d3de7aafc0252e24d8972ecd1d7e018941182e9d02eaaac30200085fffc78becc36071a5227e49e581f14d8294d151fcdde9c9002f5d09b7cd7f789dde381b0fb6b33ad0b536a271c092759080f7f747696e280b25c0abb39e958b900fa82bdd1335bfe3da18078671f939f4af3cb10c0ec1f04c6509a50cde81c7bde9a9bde3f4dc0e07f59f93c0183b1b4c66819831becb9e00bdd2fc0c22d2d0b87d50cb4e0801fde01e3471c1ac4c100bc8dc7931314e455820158b2fb211d33f3533140c53f2b47a1531ac83628100042fffdf857a15a9f32797f8fa4900779bddaa3441ed57a016687ef3b0bcfab247140cffd8a997c9e41b8c8600ef9784ef5ca246670408002180010800007fff680006800048000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 34534989576) (instOfNatNat (nat_lit 34534989576))) (@OfNat.ofNat Nat (nat_lit 34556650276) (instOfNatNat (nat_lit 34556650276))) (@OfNat.ofNat Nat (nat_lit 15538788402994998625030216686195951112060215360319098367509509718267616083138826271197680360223792212932223046042588717393451769589651366776455765926341164425767199276428534649151064003328252638792648308689406749148818904777128040798229778521542673572592377074754689851945764130162181660377996795463490938655758556260145619178184180597655256853411860257990792258937452876256449266569214460486886594993465519812156090542733057307503187381672228644010156923956638796668910649155191497756134483028762860773254033076433245967148391460097839889287285120210612936237362012117338300346466550969062641704505518707088013814360641304594198802788645941494755807738077927060462624343336184964446840350950382372834795349823215064781038346553657790372535800866871165139818803236611835897133869520337281793272942399799086503107082406905280410659872492912888222354100972676325561978949137860182310880877534782199738104473202063799995695121191669443558223640349615276539042445995845335742879964330409199813137829330493360685292975774965738440011710245131070965355025949617501333858170510897128238963986062870674391428830875269565352617163757729315912856820199643257513485358863420378783378589738914435036079154651301266217434868134323723174744947085053891298029442834674091163522555326092561107254978286845236535054070515473630071354945504672263427020082367704906252305695497187969189899339870467572836676615746070267358778245906446515418458869338163449680787994556373382343598455877131613657080518218645547649941020292977654023480065998911697548694558396209136423806628576951059039376981354459994036443184568923325626793501516619151935991938737599689224798199780962338084996001945241542498315878462209718671510339442439259472324974915380190323914345012818582857286280975081048807578153329613864909539613109523705998306108030785187434333464121958668547849885716201706286857172630048339540375247314527554031233404716572817885560395083066599870660921642556298007206353580939282441206007258435240220691826662419461565439896743889392970078322455055456705270706786441186070972905811037964422577305826271977486849742665199256261965492721839346967548722629495156988064651469752399407084296643995066441090394708981720159541642865039773783974919584995276964805931942161670940061311090993329593061326510359036350526019450738021162027694902621407211264803845233882078331029117502247946975866991771280404602835668249516966316676001646080626636326636858674215275313994657205363306101758472755598818157485300637667674194093730493039300252338492324842559059661313908242438422299996923949435062274684450440824653105198251070017985032225927952036499713556171208716213314250389140607295752107912782619987572907012218069151901992281858800212819090026060632110302749467511431424473160914997282378697077073952850182054053145386416549247808023930409261258311492216540122910400659238497724760793934014923316316518359784663958215064920668444148297091988980489360952713851944528067899587973509490065418144682577037134908632412075196115687236943307640539570058195830371515385309858723296461938524220684501431005683553848069788852861200772434807404260426893359206120815116430324933564676475712835596588676749304725518692077720337521079647644151992130682222131130464346781075273949039364496164762063717105968356071648922423209003223335767470450644232485753847816) (instOfNatNat (nat_lit 15538788402994998625030216686195951112060215360319098367509509718267616083138826271197680360223792212932223046042588717393451769589651366776455765926341164425767199276428534649151064003328252638792648308689406749148818904777128040798229778521542673572592377074754689851945764130162181660377996795463490938655758556260145619178184180597655256853411860257990792258937452876256449266569214460486886594993465519812156090542733057307503187381672228644010156923956638796668910649155191497756134483028762860773254033076433245967148391460097839889287285120210612936237362012117338300346466550969062641704505518707088013814360641304594198802788645941494755807738077927060462624343336184964446840350950382372834795349823215064781038346553657790372535800866871165139818803236611835897133869520337281793272942399799086503107082406905280410659872492912888222354100972676325561978949137860182310880877534782199738104473202063799995695121191669443558223640349615276539042445995845335742879964330409199813137829330493360685292975774965738440011710245131070965355025949617501333858170510897128238963986062870674391428830875269565352617163757729315912856820199643257513485358863420378783378589738914435036079154651301266217434868134323723174744947085053891298029442834674091163522555326092561107254978286845236535054070515473630071354945504672263427020082367704906252305695497187969189899339870467572836676615746070267358778245906446515418458869338163449680787994556373382343598455877131613657080518218645547649941020292977654023480065998911697548694558396209136423806628576951059039376981354459994036443184568923325626793501516619151935991938737599689224798199780962338084996001945241542498315878462209718671510339442439259472324974915380190323914345012818582857286280975081048807578153329613864909539613109523705998306108030785187434333464121958668547849885716201706286857172630048339540375247314527554031233404716572817885560395083066599870660921642556298007206353580939282441206007258435240220691826662419461565439896743889392970078322455055456705270706786441186070972905811037964422577305826271977486849742665199256261965492721839346967548722629495156988064651469752399407084296643995066441090394708981720159541642865039773783974919584995276964805931942161670940061311090993329593061326510359036350526019450738021162027694902621407211264803845233882078331029117502247946975866991771280404602835668249516966316676001646080626636326636858674215275313994657205363306101758472755598818157485300637667674194093730493039300252338492324842559059661313908242438422299996923949435062274684450440824653105198251070017985032225927952036499713556171208716213314250389140607295752107912782619987572907012218069151901992281858800212819090026060632110302749467511431424473160914997282378697077073952850182054053145386416549247808023930409261258311492216540122910400659238497724760793934014923316316518359784663958215064920668444148297091988980489360952713851944528067899587973509490065418144682577037134908632412075196115687236943307640539570058195830371515385309858723296461938524220684501431005683553848069788852861200772434807404260426893359206120815116430324933564676475712835596588676749304725518692077720337521079647644151992130682222131130464346781075273949039364496164762063717105968356071648922423209003223335767470450644232485753847816)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece640_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece640_q852_oai
