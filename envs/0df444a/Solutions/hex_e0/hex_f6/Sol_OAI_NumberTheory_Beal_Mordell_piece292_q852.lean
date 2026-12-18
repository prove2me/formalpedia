-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece292_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:35:22.739484+00:00
-- url     : https://prove2.me/submissions/84c7ebbc-a602-41d7-b020-349c3fe3b888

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
private theorem piece292_q852_oai : Chunk 7716448684 7716450700 :=
  certify 0x386604455002126aec0c330222a80109357602815add4431a0ec1d7945e76408aa7ba6f34755e7fa39919f4731e28b1c7010c4f893523a845cf35b5aeb804a45fee10b882db8f0b1c668ccdb9e0f1fa79202ae4c6da8c2eb3494e0ebd016b40b9b826480840af0693d4e2768beecb4c0ca0c30c4be0432e5e7e806d1b0609506f2391fe34c0c6b68c43b981e5a7283e889d38f4652dc0259cc0d3ed255317189eed8e4ca61c10359bcea5284e57097a0169805312c538da97b14002a0362f1cb75d917fd13da57d284d56c3008b4ac7aaa75162c5e254275dc9589cfecb00f664675d7572838bd8a006e5d791b0d7e6cd0a1336d7017272fcddd8e09371e95f80afa4f1ae8759dd2107640c6e7f1272eb458762d888c437747e7928af2c0ec8221d2f14d69873c493578f3299bf0334a4b109413303018180c0c06060302f18180c0b36060302b98180c0a56060302818181814842597d44136e96e9411e5c63f9e06a209b74b74a08f2e31fcf008f189d5c2206119fa66580478c4eae110308cfd332c023c6275708818467e9996011e313ab8440c233f4ccb008f189d5c2206119fa66580097e1edab73b180e6c50012fc3db56e76301cd8a0199722b4b0261c6f99c700eb1b9a47339be17201d637348e6737c2e403ac6e691cce6f85c80758dcd2399cdf0b900eb1b9a47339be17201d637348e6737c2e4004ac5611f6967731ca61386c80758dcd2399cdf0b8f412b15847da59dcc72984e1b201d637348e6737c2e3b2cda2bf1c328b7e2f4e211ae01d637348e6737c2e372e3f401915449390d28b6881851681a03c9bb2b8d8b8fd006455124e434a2da201e0ee970d74c8fb6ccb8fd006455124e434a2da20609a2a444fa10b2ccb8fd006455124e434a2da20609a2a444fa10b2c4b8fd006455124e434a2da200c6ae91c46aa301e38920a2a409fec898e00c6ae91c46aa301e38920a2a409fec898e00c6ae91c46aa301e38920a2a409fec898e00c6ae91c46aa2e1e38920a2a409fec898e00c6ae91c46aa2c1e38920a2a409fec898e00c6ae91c46aa281e38920a2a409fec898e077886524d692702c8a30ab4846cf2d86077886524d69253d8669479be1647578601a4d2dd29e90bb5bdee144144d2998a01a4d2dd29e903668b175ff5b19f7a01a4d2dd29e901fdded3291b257ee19712eb806b953199f1fc06dbcecd2696e94f402f9a1f61e8abb3ceb1204d50075239552ce0ad69b1a4d2dd29e78dde0e1e653cd71fc0fd9a001f569681570aec80722cc4d386ef070f329e6b8fe07ecd000fab4b40ab85764039166269c3778387994f35c7f03f668007d5a5a055c2baf2855074c326ef070f329e6b8fe07ecd000fab4b40ab8575ba4c4765992576c39c5a5f8d3957396015ac451c0a4aaab4988ecb2e25e6b55b56de4c2b8b1c036f0a7a91d4d3e9311d9654e807f344ead855098200aa2b31272222091c99d00fe689d5b0aa1304015456624e4444123933c5a0cbe717d78a77e01d234e9f2a29088247267b2113c51fb37ba4a2c68c76c034fe0267dd63bb6dd879ebd2e71d22091c89b0bf52cde7bfd4b086f3401751aaf9e54d68fd439264882471a7413e6f59d57b3969c5005d46abe7953563f50e4979ab1460cf1508ba155a80b60accf0052eab567ed05618092b8251a16b31c71468a2812cf52abc6ced9a68f82e9804f2ab4a2a86ab5125704a362d6638f351461451a2883a774b2213a53af1166480300055cf329a8125704a2c74ea38c5c2100305d367572d43427458d8d9004aa162d6ee06f371d94692651e3142482273e28a39f1442e1068001680000800017ffff80002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7716448684) (instOfNatNat (nat_lit 7716448684))) (@OfNat.ofNat Nat (nat_lit 7716450700) (instOfNatNat (nat_lit 7716450700))) (@OfNat.ofNat Nat (nat_lit 1087080613823083037315017911189074095657705291078537110037695031250694572567042237623823425106033906707080785830167451022853674029741485896861495339580417255431913260859933821078099278940194030527235393548736206453390663109026238881959953377651152490736043711545903767255417714526104056942348190444948216786890579926916932815070018998317164451114213826831341464013576051822587245689043617821318782974042982794365225407261548234544836630055815169099489437803090053358950168873026167892700831664367338095580358677920326948199932404309010705245532163681243371319742522412651817709115625534581551935735433431291119292724220856448818876652477332118405059463458336784316624128826361622063331871935461736832430696277874047400086540460331368304579702552793843246499259358639510678833272762580994194826315626544336757682726435688208435506442786127148582518835229666420061833501255981788992846429238578807419619203105787610168352594738213579490253783220532208790073638332372017583043467584446379564587838755400721299035322730482767136170165101762553825573424320279840935558820383033667105557620761991166889823176620105096045308500941321560529583972257547867040019245552200404309453491433775506633882512983923409436233643900184924974107783678193741066108592882699952132731063616906084292754486916187987907142845181322382226295680401365372356794879774333978115140892428831761229335230676831133729517234508411228857810522695782602036310593475425874470357083428440150723100236015728590377936323986966574101731514751673865765008813047025752308842475421072063799891144324269496623903798911118238234958481415310731086603305589392121598464735407173927531710669769685636606635843339989166069216663123533391209615047510377141286526770503910940034540306488178308223447269214553499379869397192177205455647316420286717789561959125973938949372406301761839777274125529486903360828424537802144958697213228650447872814201180897744781115839190123077646878210384159752119053207563595895719972394466141667393010721315598123857333438617883103806756437949460234473764721853594582674165978965293688361750354629148779956064397545583698395069366904717006804418994996852701754989642980881288968685793581168594631953117969595215196493396190747433767327741154453055785948495244784315795170022617760601156143915950629406265160090387004448835190246915138848339679710169768629950032166325377027284439991258834886263844585024912274725735366532447626659097735594580399929611645367753939223800879463153655057009679155653080520397338312347108537332879462709173466001996289142740120446826862189835535186041868036304103506964025764349013444820920483914403202711375783185975202472881834573306894680853301781655395352351148050280988174937146753035989665054473768844272529747158804670956929126317816895649451428982298647912372033128132288464729261321667015489043263734992670623207380667103473703999583481212935971072274257358815513470624699588821717756430885147869811555036872707495620990415441238634978543504201104210816566850240782788183991783130355961014569080812907607962250365789945538089040413043745785891394252698191510332241920584616245970203750053549599445210881604543056858612168760211821841615868495943100706938752937230337) (instOfNatNat (nat_lit 1087080613823083037315017911189074095657705291078537110037695031250694572567042237623823425106033906707080785830167451022853674029741485896861495339580417255431913260859933821078099278940194030527235393548736206453390663109026238881959953377651152490736043711545903767255417714526104056942348190444948216786890579926916932815070018998317164451114213826831341464013576051822587245689043617821318782974042982794365225407261548234544836630055815169099489437803090053358950168873026167892700831664367338095580358677920326948199932404309010705245532163681243371319742522412651817709115625534581551935735433431291119292724220856448818876652477332118405059463458336784316624128826361622063331871935461736832430696277874047400086540460331368304579702552793843246499259358639510678833272762580994194826315626544336757682726435688208435506442786127148582518835229666420061833501255981788992846429238578807419619203105787610168352594738213579490253783220532208790073638332372017583043467584446379564587838755400721299035322730482767136170165101762553825573424320279840935558820383033667105557620761991166889823176620105096045308500941321560529583972257547867040019245552200404309453491433775506633882512983923409436233643900184924974107783678193741066108592882699952132731063616906084292754486916187987907142845181322382226295680401365372356794879774333978115140892428831761229335230676831133729517234508411228857810522695782602036310593475425874470357083428440150723100236015728590377936323986966574101731514751673865765008813047025752308842475421072063799891144324269496623903798911118238234958481415310731086603305589392121598464735407173927531710669769685636606635843339989166069216663123533391209615047510377141286526770503910940034540306488178308223447269214553499379869397192177205455647316420286717789561959125973938949372406301761839777274125529486903360828424537802144958697213228650447872814201180897744781115839190123077646878210384159752119053207563595895719972394466141667393010721315598123857333438617883103806756437949460234473764721853594582674165978965293688361750354629148779956064397545583698395069366904717006804418994996852701754989642980881288968685793581168594631953117969595215196493396190747433767327741154453055785948495244784315795170022617760601156143915950629406265160090387004448835190246915138848339679710169768629950032166325377027284439991258834886263844585024912274725735366532447626659097735594580399929611645367753939223800879463153655057009679155653080520397338312347108537332879462709173466001996289142740120446826862189835535186041868036304103506964025764349013444820920483914403202711375783185975202472881834573306894680853301781655395352351148050280988174937146753035989665054473768844272529747158804670956929126317816895649451428982298647912372033128132288464729261321667015489043263734992670623207380667103473703999583481212935971072274257358815513470624699588821717756430885147869811555036872707495620990415441238634978543504201104210816566850240782788183991783130355961014569080812907607962250365789945538089040413043745785891394252698191510332241920584616245970203750053549599445210881604543056858612168760211821841615868495943100706938752937230337)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece292_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece292_q852_oai
