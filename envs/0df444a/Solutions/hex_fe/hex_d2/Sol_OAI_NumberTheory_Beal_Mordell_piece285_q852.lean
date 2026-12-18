-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece285_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:49.689522+00:00
-- url     : https://prove2.me/submissions/27c9e936-cca9-4689-9eb6-e0c1191f45d5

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
private theorem piece285_q852_oai : Chunk 7711645788 7711683364 :=
  certify 0x130544c9d0b0723fde81069c47ab4ff8b78270c0141e01fa1c388d5d7e0313fbb292dfd404b8d7cb0345dbca8a217fdb05f81f052273576894ec2fc03fde6fd687152eb37e0460b2abca73687bab040984f018d1d0bf030f11e680a3665eb4ae41b3331cc90376f30237136445f7a0366fbf9d7af0a81deef240a595a44e3521b08aefa66818b2a316c82f8e1befc03c47131bf7eefd1d8be4804c48ca28d6855acbd0282117036b939b937a0662ed685c4922bebb0381659bd0be76b5d7a07fc2e64df2ac67fc55c7022e9763dfa842ad26d965813cfcf96a1195d02bd0220dca60fd6b8e10f8f92009ba3f53806032b703205b48cd415712e1d992062f28d7656b86026f40bc7d987d5c9ecc8de8069ad6d5b10adacc04ee8e255bfc4b65c81df5da90569b4bd2bb0c004e9f2acce8065205e280306b1b1b51abecc0cfe97472eab9d7e5478e026fcd306550da26e401d521820b25fcd6e0090dd469606a6efea7140d3cdc796994e4d5c80c70a0e5073f332dc05a24fb4bacf5da361bb9e6ec816514f653076abe5cc10307d0756fe636b921ec8064e4be45ec7a42dbf360bf7571ee54b92e08175dd7bd58bb442a8a52cd028aba41fa13c9701df81a0a2ed1c50973b097fb2c0ac81233db34f3d10386026cf8d34efaf67b902129b5405cba465a100685a7d3a455cddf48767b23472c0c2dcd8576f9edf0ee0812ec2ba5eaaff1f8deaacd02a9a12d19dfcb6205ce107eb029ca396e50b34051a4ab7267b850004222ba60031b312478cebad3a20c2bf9a81e1658e1860326b910af0341d4c4f0685d702ada79a1437ed775b3b56b2c745b11fa9b72c04dd3057fb2f2aa3bd5459e0363f07b814306c3b21fd433830ced673ece4800453c5f73c56c9eec0ad0a0e3c9513994c0f648133f92fafba1e98b90136039f7d7de61a7d113ba207e280d4925744b2e71dc6fcc84bdaca4af99202f41571ab37fba6e40d61c64db9331e4f76074c041d6eeb93bbef405cff50194aa7a86802f19e053b4dfdf724d1b2df3ff250694dd91e2098a01d7fe0e496bd5ecbb03094dd5d194bcc47c3e380c4dd5dd66e8cec60ad79d101c5bacba574b5770d9c9121c0b8b77d70f4cd0228ce9ead9b83e6438202d7de3d9955ff699b92cb03616eec6fe24361a846d68159cdbbe9436dcb0208462f5ebc2d9fe0e180b35f5b9cdad6beab57fcd03018157e2ef159b969986d9c43f28b1250cb0262d630868f2faff4e180c5ed7eb18512acf24f233c0f0f282f97e715d9d2cede62ca41af2d123240bd9e9875aec6d155e809a524f99d779b2be62b2c0f25eed50749435a76b5165b57d607bf7a0f1c0217875f52fd46781206459340ce57a50333c03133c9290974256e02a666e6ffacaba7a3613340f2ee3383ba3cb65c616c52b957d55b7d2c3030b6295cabeaadbe96180a3cc4bda4a4ad01667f64046b39b99b78e580a3cc4bda4a4ace16bcec85dab594177ee38124cbb8e2ba4bb270dbf8c4477a0c5b59202e56722b49d49c35df941d3037a254996be50fdb76b328045196b3568d8e4bd100935b95024dd59ae83034181a0c0d060669a47c16a372bf3683240a82546caa8ca62349860730a78fb50bdb52aa044ea5db9b8de401d1247a6b75f546d8b39e01fe3655c7ef5ac37b5c0cca56859b16ad1775f75ad420eefdcbbe2da9ddd3a96d57468a4e0a94dc54d09d22730d6e18953f6bc9030883666e1b07d96da309e14b5746ddd1b0e5cc266c122d2091e6c6c09695c90a86cbb9007a2dc06713516e10b6d0442950238a793340df605bb18e2d1be8dac339af57f205a9df24881a92747a973661c897353fc90c00a95b206fe20f0a859fea9af3ff3effcd3e8bfbd7ab5f39a71e132297d63cc51fe980e949feddd0db7ad417fb3ce881a7894d9bf8a99b4df1bd1447f901743514e380d43ddd5404b51e2ec0edf72b5abde615851876d8d3d2b91e663b32e362142c899a1ec685f779606edaac1be292f611d45ace982530f778e07034eca83357b8ae40baa6dbb8650dc6c550266e5a54fb7ce49516f95f79d2b5a4439af059f109f6581b4886884edeacc666493aa5d6b4e91a039201b37b33b1ce991fbbf037e36e6ae1700564bc259b44be990571ae38cc7c39981c9afd628e36409c165812ec98b82292acc8d122ba169e1a65d7a06915aa828b1d836b55b27492ccb2828e8385ca86342b042ee36caaefd058a2303640ae879dd245b56da7d750c97106b7452bc41c9033fb0a6263a914c5d8199a9cc10f35ea915159e74fc41943b1147883287422d2a1870c9777b4b7827f977d502e5b755b3d6caadb7b892a56462d51fd4b67173e2130184a694a3804319532402dcf0a60b5855d9e3f863f84979c1752c302dd680c4cc9453083d84bdab50a385b8b289750cfb3aa6b61655938298a20b0ce43075b601d5fcfe90bbe2e2e3e80057800097fff97fff780002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7711645788) (instOfNatNat (nat_lit 7711645788))) (@OfNat.ofNat Nat (nat_lit 7711683364) (instOfNatNat (nat_lit 7711683364))) (@OfNat.ofNat Nat (nat_lit 27234693951304684984066067731352054589936618777605390213451757530116857339030937938126541180850415406993895448082771232766788471239849772457799203523725651826086527675640639684719215979717587243372569071395253243847849422734221387387577576377901366489002512996080918795174649184758215321127002752498051159730946165746786883907070908663804368316490061177201924623113423127601426113850748152343800812045047063753826290556458511288135312744883114190200766437420288512478273443490297523409592919714910390126096206307224726936098286388929567227585500066957253834842953678156410447863796633291177037678089037959300760744520913568726771551259517329327815372136322569309770055704648882164004230673083546064945588193364975063794142969235981957113593933120731112884638505430422400659476863119199213483358853914772179882252723389310235340604207244023379400661929869747996083023170936487505704546066349361572611510037868291499598026661202262970755407167712041886746399545960672185422930562246412196221575104327126260820110102089870770324551574307567414657713396827983658796787285409285280222539413193671105548963358585844738396873661990548189061495469729448372572369211975889689974700865761740889706678056715446408883166948563572120694942248195070767444351614776646657850798446863354036914625796466706266405370671569714869712722221212429701843237299363147990244073197635091962245547172611516707621624824507662198534912680946179512154769242189904500108250131216540389599941214156835856195239580083680899137555722383311014808878424736039835171032902186066986449614955481941839778023740107758472013079650134615252999079999204248822090127435790267237793870920081229530801835885290241617721256901554059500941298707866353078883132629700344524243242968457705811995842633309511252156563396153504376994893701562568545085659203497635127471051881645010769190319239962305890837820316826864400058908281060460918071073284459271696676094766597469571703170311770986871005371813316815955514376327562744511080394571998281389140922092507738941243365293918965637887347496369345042856131723027032706728588869412196204045633392758647059444164115674653666591941733077397839581640137174726935990962267352050393938005323846296463548962246274425472490407447170629478643601921530297134590588942437634395118331640208395768043311343213446120509343037004133771213782670725902273922729621820397595130608549889121747669120566825351401849634261086232432033858202707886306611769451897153787414604904762956726339081986876082701961776091697291690296080885551845628725772497227729370545690945957680560050987976356892504567400981651948001380952908808290309252307848663189848328449125116631788816984262926643824269381904011355092693322189983127871818673412521013623149646466879154430927123914746475531128305702254554275490146264573631648449153787303832393786276675160338368099673567221839599847699157371358370138761337931591994238913454105418530849959798654995971314072753609506332001782408194525399775306835196121327949875167482625174354550025838834115256330078659075747857691491594420646663342242709279039955416488564555830611916740301646383511181659783201256366726061184838394579901688921469288181468812935145277301813004968541972190777562382607746875305056590771470639998257978129985049636123288386191683110553069346894952896100318796782847651651066481948052357811882276425120924728190736399102739724917953673641224726851119105075577218362783185730302116877510609716586424173772634422952776347748429972867307117328873542212017920573727148079550780957577932445113738210627546413421043563574472213055408722077698236110643436928402335462018480260558942400170839097287704855480454603117431615053471767897843350979043210615917404984237127886776259950081998669285834883256589274629919685846802214106701329097173946796406516545040818993219045683027391381371574511566569689074809409630063741752693097156460995501338267059822163074795547415092938345944662735859655270939543779327260349186607639611211276835168533826099577030342080284616503599164918065982407704970892452666051781424279235273453417593842110942664388574316496742203138290511522934456334284915049643660632959419055630809082831516323387817911895372558168348513232246122303630543392239138790046982957619377330199464985431501064931255107506938156941313) (instOfNatNat (nat_lit 27234693951304684984066067731352054589936618777605390213451757530116857339030937938126541180850415406993895448082771232766788471239849772457799203523725651826086527675640639684719215979717587243372569071395253243847849422734221387387577576377901366489002512996080918795174649184758215321127002752498051159730946165746786883907070908663804368316490061177201924623113423127601426113850748152343800812045047063753826290556458511288135312744883114190200766437420288512478273443490297523409592919714910390126096206307224726936098286388929567227585500066957253834842953678156410447863796633291177037678089037959300760744520913568726771551259517329327815372136322569309770055704648882164004230673083546064945588193364975063794142969235981957113593933120731112884638505430422400659476863119199213483358853914772179882252723389310235340604207244023379400661929869747996083023170936487505704546066349361572611510037868291499598026661202262970755407167712041886746399545960672185422930562246412196221575104327126260820110102089870770324551574307567414657713396827983658796787285409285280222539413193671105548963358585844738396873661990548189061495469729448372572369211975889689974700865761740889706678056715446408883166948563572120694942248195070767444351614776646657850798446863354036914625796466706266405370671569714869712722221212429701843237299363147990244073197635091962245547172611516707621624824507662198534912680946179512154769242189904500108250131216540389599941214156835856195239580083680899137555722383311014808878424736039835171032902186066986449614955481941839778023740107758472013079650134615252999079999204248822090127435790267237793870920081229530801835885290241617721256901554059500941298707866353078883132629700344524243242968457705811995842633309511252156563396153504376994893701562568545085659203497635127471051881645010769190319239962305890837820316826864400058908281060460918071073284459271696676094766597469571703170311770986871005371813316815955514376327562744511080394571998281389140922092507738941243365293918965637887347496369345042856131723027032706728588869412196204045633392758647059444164115674653666591941733077397839581640137174726935990962267352050393938005323846296463548962246274425472490407447170629478643601921530297134590588942437634395118331640208395768043311343213446120509343037004133771213782670725902273922729621820397595130608549889121747669120566825351401849634261086232432033858202707886306611769451897153787414604904762956726339081986876082701961776091697291690296080885551845628725772497227729370545690945957680560050987976356892504567400981651948001380952908808290309252307848663189848328449125116631788816984262926643824269381904011355092693322189983127871818673412521013623149646466879154430927123914746475531128305702254554275490146264573631648449153787303832393786276675160338368099673567221839599847699157371358370138761337931591994238913454105418530849959798654995971314072753609506332001782408194525399775306835196121327949875167482625174354550025838834115256330078659075747857691491594420646663342242709279039955416488564555830611916740301646383511181659783201256366726061184838394579901688921469288181468812935145277301813004968541972190777562382607746875305056590771470639998257978129985049636123288386191683110553069346894952896100318796782847651651066481948052357811882276425120924728190736399102739724917953673641224726851119105075577218362783185730302116877510609716586424173772634422952776347748429972867307117328873542212017920573727148079550780957577932445113738210627546413421043563574472213055408722077698236110643436928402335462018480260558942400170839097287704855480454603117431615053471767897843350979043210615917404984237127886776259950081998669285834883256589274629919685846802214106701329097173946796406516545040818993219045683027391381371574511566569689074809409630063741752693097156460995501338267059822163074795547415092938345944662735859655270939543779327260349186607639611211276835168533826099577030342080284616503599164918065982407704970892452666051781424279235273453417593842110942664388574316496742203138290511522934456334284915049643660632959419055630809082831516323387817911895372558168348513232246122303630543392239138790046982957619377330199464985431501064931255107506938156941313)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece285_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece285_q852_oai
