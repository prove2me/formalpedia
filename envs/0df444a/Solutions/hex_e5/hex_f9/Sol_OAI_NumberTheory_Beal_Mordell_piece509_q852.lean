-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece509_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:04.870857+00:00
-- url     : https://prove2.me/submissions/c87d103b-a0f3-4169-93c3-7cf791dd1d8d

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
private theorem piece509_q852_oai : Chunk 22863773740 22867429712 :=
  certify 0x8f3be86712ba004b471404987a45060bb036a586063b021146ad3d7d8d5c7003adf118abbcd2bc3d8a005ea87bd75d71b04b51408ffc276f58cc8b35e807417027bb528af37d0c0d2576dab69768945e8104b3cb36f7e9f725c103063f67e7c8b599fb8207183ef9d483689cef40e676a2f2a3b2366025207e1706b6ceab32b2402d3e08d3b122fe3ce080fc7c9d2fce47350349a4d01f1d0b666b7c8a6a7539206c91748a374bd11bb00ffba0512504128374ca58000ad6689a535ecc0e785417524d899f76073d6abe5ecc84178084701ab00644cdf93e0c7a019ed9f78694648f79cc7008f8d357cb3a5e9babdb1e980caa060397fee43b8fd41bc34dbcd48fc8378a012f40b140b7cffc9a869375700fbcdab0836f2e9979f9fc658a9e73d2f448c30164a929dbcc26073b8201dba32730157603455f7cf540a1b6a988aba97b6df30ec630df43695f5bf03f6fe101fc9350211a019a0082be9391f7ee6df4485ed96402b8ac7648d1a9d6df0110ed69d6399e69c06cb002641c8e223bd6f0b49662981847a2863b5df8b4e8c60dfcef2dec1a57bd92012c9fb86ab65ed10bf00d617b44d02e91fad4be5a20025d577072113b2eb7af6ebaf963a7289f811cee11269ab4cb500df1154c61b7365a0bda9a01f4bbe483594ab2d8b720b9eba4d2c86382000491ec7e2770cee4002f5b034b9ee94c4a9021a601242b4b221ffaee33b970494e47247958201f9c5f470a32bbb58ff7561db0314200b728751e871fa133e9e856718c57e3b24030110a7e09c7ff5de807f1d9c508cad40c1560034c03f8bd8711721eda7a36c6a3c106353809424cd002122a9c7b1d59918404c8d8b9df26a30402ea7ccbedbb6e524c942caae052e6edfa590c32d3a236c23d3d972521760810b1a2e8c9319896ec02988b095c2bee2776050eaa640686a2e37f016157e8b7b9bd73960614905b71da4edd6f403dda0d1080a6ec44a8236881aa7b804e52ef6b4e02b5f080b13c019018205393ec29682880030800003d6ba59ddecf352e186045bf0dfaf771e3cf18d240783c13df754d5ff1b0e4818d8a45e318094d019f1c08546f02b4c3815df0de481afd891f7f652bed73f1c0e39901b7fbdbf0097e0236a226a12f6e96b1c301c72d5602cf8cf3c7e18072dad61789b8d60d41031cf3936182f21645f819ca19f384ef1a725c1033f25c8ea1851be6d96e581814faa0a31f7ff18fc02714c73b96118d889989603453ab989ef79be7f11402b4c2ef4111233ac148e0302d9a1b218a6efbb0319b15b77be0d1dea61803cdb6c6b80f66be7978c5d5c03f1f4f780c8563375f2acad92d7f5a6df6bf64b00aaf521670f755a4e820187f68371e3407cb6092400efcc8906296765dd439b84679ad0dea091402d07b757e11e8751779e680b49210b6798beb4e84f438b045d5a8b9158a01cf91a6dd92747f095fea354051a772e6d673465c562cca12efaef5624ddcb02e75a6cd6179dc459f80004853649b797143436d095c0ccdde801815ec8dc7c4c50ac0b98f055e841c9002e6fa54c7789767e4d7fdd3808886b900b0e92af299fa51ad2fee78069c0bed4c03f034f00f0b260b2948af4761800ea15be0af555b8990b6535c03c05db6c64d9dc275d8a8d8f4ffcbab065bcc701a88c634ff03d76900080fffffd1397c6f9a4c56fc4d12c001984d24a17e9c670a28122acc878c4f1149a0432c02f949d9b4bdab995ca64804993be4c23642ff830c0dc201524cc7c0d8af8606065f88d4aed6ab27040310ea2c2768108fdae281dfb0b28ca94d6ae2511c0b951976fbb6483c24e28102d97d553f18f0b24f1c0a1e7c285b2a7f459f86018834abcd1c5ace7d1140cbd83b3da5f26e55ee28116cc629381cc767cfc08efa8fabf8e7d19ae0809967a395c512f80870c039de6ca386837f7260804e8d7d0d24ed1b88c1035d2a5e961b78ad5d81bb775dbc514d3ea8e2bcd03a84cadc4e3a30b51f81c1fc349d4a0a15c9e072c08003f80018800027fffe80003800018000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22863773740) (instOfNatNat (nat_lit 22863773740))) (@OfNat.ofNat Nat (nat_lit 22867429712) (instOfNatNat (nat_lit 22867429712))) (@OfNat.ofNat Nat (nat_lit 8326755228644462705682479619041633674069279864446956115548502521356387196208464831263978222800179399636015753521033603312642314746231276277942731214754113862304307157929450610757306952656336664014942092260013105693684920652239632756434621946645792116100283382393996768857063638981571316227222575924436150665751148644311435797918026067451646404640366235202061504955043517471878370427716883327455655465422635201711267868470388085804442732670071123257123164575049578561454689025573455379448039260928337196505971630685480605119304154009451633404240865188238297238391517185151185158305685246216178749554292405208691163732962741592387338167985220182845248251377407551756846234454850007001996888232230677587792767620515238971466221964349363009567155499241732192259672808493809757248615922469123367463429451744363306207565042184628444502002058577167657273017987817200158954075149874544253736907297764744319005247990473732750234526062307024836390612840302854170603338702390214790728185325728638738731120489670380027783012119493986275869335657493301216390143903051363407054289273609353118148593105136329667603129714756140969001272438290551568515473895362713826424353131585762532750416901389495555034663776013964591149785161071066366889118286898633388410081086496712396589743787955419178097184311866340073314704803821165868815643021193264609707866837735597889533175997566691276652037684216940660178365937974301705005623409406199874595797638485430820600286348888281631939284966496472120030411477499372087588252601053353984125802677757400227793179576523767056432611420155235210763483265463404976698383624844773762806089553862864671408804169286707757157267044017630446288473757553395844288162003472434882261684739445005326036897983560880248903617682004799522208535645874864227176886454080047900430039043356197355313654348975428112240766168956807391557188452710639455366906606655413114489142492563894721158204487893593952322666585442745454142089839385834799157791837843027653443399358032538170572039213461223417469286628321318426083370782030733598899391675012186117938916704337948545871985870207551918972296103493700329343699458968074065805639505924173762322744324206021006902022412009219275803430598375931276624502547336460516591472801178004838214085055527825586864772040392796973652812990542036494066529416185655686224500479509523826680848876802135344838090442759284794010775011260072180042827015184935051812531743689003282150990559278499352886337310797773937085088277403841669734268660882766267853770110872836560796553512668237632406310327586716037077675771340638885385466617966281755366424204677624023398331483926296069623711921442540581855748115920048106480924797612319162822395172010422479155618655582292772604325634584444091893032565593308734288635152911652644955080745466593279003601993556885207493690204253696792350068291441239313069398395948616871343968699934039433991864294779748565847567925426204272304738100216332223069183280194679000045177324878330205242406615036200986536265146057396022878951306193215837669715301755618357528853259637729438903457629724869742105679083818237330564255710867063683379413647381342651797174985427446175531505562359502578596184763564032121220749022275132813228910181528566190071796543638804217458272683117236213634413052318878719644132427610219014886633031701944032419751584502882925065341648938776504576230016720709257271760749269849691657907387647777013101437766790990767987990326199827786086127107097898620376876402430984675049728268038044903343834617335859202242379781) (instOfNatNat (nat_lit 8326755228644462705682479619041633674069279864446956115548502521356387196208464831263978222800179399636015753521033603312642314746231276277942731214754113862304307157929450610757306952656336664014942092260013105693684920652239632756434621946645792116100283382393996768857063638981571316227222575924436150665751148644311435797918026067451646404640366235202061504955043517471878370427716883327455655465422635201711267868470388085804442732670071123257123164575049578561454689025573455379448039260928337196505971630685480605119304154009451633404240865188238297238391517185151185158305685246216178749554292405208691163732962741592387338167985220182845248251377407551756846234454850007001996888232230677587792767620515238971466221964349363009567155499241732192259672808493809757248615922469123367463429451744363306207565042184628444502002058577167657273017987817200158954075149874544253736907297764744319005247990473732750234526062307024836390612840302854170603338702390214790728185325728638738731120489670380027783012119493986275869335657493301216390143903051363407054289273609353118148593105136329667603129714756140969001272438290551568515473895362713826424353131585762532750416901389495555034663776013964591149785161071066366889118286898633388410081086496712396589743787955419178097184311866340073314704803821165868815643021193264609707866837735597889533175997566691276652037684216940660178365937974301705005623409406199874595797638485430820600286348888281631939284966496472120030411477499372087588252601053353984125802677757400227793179576523767056432611420155235210763483265463404976698383624844773762806089553862864671408804169286707757157267044017630446288473757553395844288162003472434882261684739445005326036897983560880248903617682004799522208535645874864227176886454080047900430039043356197355313654348975428112240766168956807391557188452710639455366906606655413114489142492563894721158204487893593952322666585442745454142089839385834799157791837843027653443399358032538170572039213461223417469286628321318426083370782030733598899391675012186117938916704337948545871985870207551918972296103493700329343699458968074065805639505924173762322744324206021006902022412009219275803430598375931276624502547336460516591472801178004838214085055527825586864772040392796973652812990542036494066529416185655686224500479509523826680848876802135344838090442759284794010775011260072180042827015184935051812531743689003282150990559278499352886337310797773937085088277403841669734268660882766267853770110872836560796553512668237632406310327586716037077675771340638885385466617966281755366424204677624023398331483926296069623711921442540581855748115920048106480924797612319162822395172010422479155618655582292772604325634584444091893032565593308734288635152911652644955080745466593279003601993556885207493690204253696792350068291441239313069398395948616871343968699934039433991864294779748565847567925426204272304738100216332223069183280194679000045177324878330205242406615036200986536265146057396022878951306193215837669715301755618357528853259637729438903457629724869742105679083818237330564255710867063683379413647381342651797174985427446175531505562359502578596184763564032121220749022275132813228910181528566190071796543638804217458272683117236213634413052318878719644132427610219014886633031701944032419751584502882925065341648938776504576230016720709257271760749269849691657907387647777013101437766790990767987990326199827786086127107097898620376876402430984675049728268038044903343834617335859202242379781)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece509_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece509_q852_oai
