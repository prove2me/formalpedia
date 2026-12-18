-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece367_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:00.329092+00:00
-- url     : https://prove2.me/submissions/837fce51-1a81-4de2-b53f-dafc542f64dd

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
private theorem piece367_q852_oai : Chunk 11621861128 11623693024 :=
  certify 0x21d7d9bd654a14d60fc0241f04f5e56940e7601e2b123bb6cb3fe0643018be1c3b39b1ad50e82063082fee0d0e34c3b016d712d68ad7795abc409a0766ba02e90fd9603b00c8e62d3dc55d084131e5818378620ca004ec22fc038c2504eadc7e7f27228096bedbf343bfa8dc05f90aa338de4e4f57e0224abfb315ff3cc3b024cb053a3dcaa58cb8203c04817d915bf2a2f406f6393003f9fb946198e03a8b21da9cef83e1ea4700713dd458fbd5b49d8017d8bf058846b9ce90c08df3f9d98b45ec6e020c6bbf9faf35bad04300ccbd409289fdf69aa1d67813333605dbdfde6dbe1ef37be280f9adffe379f8ae0334fdc66e948690e3e31b20d9f6483be4003c5266c80155f8a3eb2ecbedbe2dd410940b56b29dfd248182541dca7f887688fc0078101db8d6c041462384a601a9a372e450da236eb362675fa3e79af57cfa581d0749ecb7629aeb0c100bdf3476f88a8876608a002d4619dd0871df03f0099c83a5f347c8680ac920105b5a0fd4914bbe90401a47e9cfc82ec8f893c032a80f6a3ff0937a2cef2b348dccd20b89ccce380adbaba5f7ffd8e43d000139a7ccbc628deb544afeb80744a195dd133ab4ed4180a0c0506038098f465908941eee3cb005def5c4c3dcbf7195c7f11b201de6ce3bc82bac3c6f8a1c9a7cfafcb9872480134be83d8fb122ede9eb94c06b0412b2f527d1a73a6bd5ebbaaf761435b1c026be9c1ea2f5406e011a975b005289e23c0f66d3006eb9daccf45d76f000a500020761c9c40ed5d75ee70c08268b4afb7b8998e1fe9603fe1b733ca86713c3f008863500cb9765b0ce63810ae06296f8c1fc4028c9009ad55bb76c7ee74338a02f3ee5d02b56c9ceb04008c73eae0627af67606f620e07270a93ed704089e2fb3cf21ef5df7e04ed1e99ef752e6ebf534b009b98a1c20cbe6e57a02060dd6ca5207d4f5d2cb0334fff12cb95b22c7a01a9c982ec6c3615a7bc70227c06afb855f7db81c05c525389458feec02aa8dc2f2a7c6ec49a28136efdac82af0cb16bdbcd014f2b2c974e96f771f8014cc481b921c7213338aa3d901ffe5096d7aca15b7a1684f91027691a0fd8f2c01e6fe1b6aa97610dff519e0160862fa253a50d3d82a3e825840047566464808fa751bd043c4a4efc02f9baa6a67050c4d2f8e0395990d516899b2e32e046b6ec9000f1a723804812f4e5856bd863d0063becc872b9a6231618074b79db016974db9000564f8310361d9acacb9a01a68508bfe2ab378008e8000ed9d0b25250becc59488e0560b6f6d1b4b456a70a4b010ba373a7ed146828218197c727be5a1c90615e32c05caba0c1fe47c6bd686044240c53866250f9b1c702551f81666a3d0581f812da617b3fe50d992e71c075735145f62e7ee69f09603efa013a0a4a83e8a9f240cb80acc7641bb7447e014139f4a98afa7523914039b3b78a2572188148fb1dd35cfa8a60fc040f0c9e07f7ea3c05a2800ef4466788abd2be4101bee0cbb63d0fbe720123b86eeb64c1c8af04068a726b3761cad1108603b7fa78412d0742dec30363d16dbb1944d947a065159dda44c11fa13040221cd9e6aab9918760359cfdb4ab895e5286013407866beebef6cf301e804f15eab6146304679549007e2a708ee184d391f806f7de1afe3ddaa5e6450345c95468765851b817b18fd347579aa2ec0504b564bdca7e821e80456e1c35043f56dc09c44b706ea457337600a3cb224aa3430f3964702cc32b67bdb44584f82046853d863858530e408008c8002d8000a8000680003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11621861128) (instOfNatNat (nat_lit 11621861128))) (@OfNat.ofNat Nat (nat_lit 11623693024) (instOfNatNat (nat_lit 11623693024))) (@OfNat.ofNat Nat (nat_lit 4660007552204762865550509663585725533387392961027890041836185908196338571794504529319863438459803938960325488908161427523857228340414470813066189061211853831614768026566838545347915908993687220489253106158787341080526501286910032057200698374179461312943146527103868453328269867522898261290084954028977317034636501698048893192892882342886184420694182187109996861354051513524529321572579815411235088215741509621586387269299990338594443669044724888639662670665316675939972837134901354477115037362689755913273020040624172779439175159072841846369593167491699265979414060029470995788540017711009181316377872478297391132636201515082212382886332622124029859582370738266851499645558362959232385774876678312669046141935158247012085267049509016649916550889858586859327887833542705187684643363138434798434548972677739628539520243357751924281707444691067855049294512494967732325820134982700097999908261559408103874389979695722718773940468128783352299107304741111508800072980476246434324119501516297407159727441060168825395780834251271291739093090501326720656357575086201652541405880825295835969830660671306152167920273328026499595808852990863719537770663790495624930859677886946468424385712021457303874879009435853786875822685858002430504629601866345869428091749214633072803849546287412421951330828376958748854869124971459714403767167133897486498290206375700887559736402203189693286900717275331849964518830920961032300553796091254643465204666644804760842201188505800219619543034198083484391537614029381804344968563139767037019346679970126791824897660158242314836078950897467279305314393827303957450653137211874780049251121397061803105591969710536615022392818078740622191505713793373805683295589417988537532902302576108119533842765222379999846079503941926895722615904463417213916077183286031745326519127395956553187686363217158369068889248039444421673038765733008486315318270212785628659425870077133227525381319574151392534264092304018549307814585120666762884289223349456737684987024084208017500318699338858664202122940341239309698881253045970751045401401080070378957250972914529633808830558327771336670319696705667238290048057458752914583305031205782099170463125065442682437615375393598319900839297684850454222426876047947328028886442905662223733685541271428311748899390412637045147946791953726419049746757799144776972765384708642443285463526164563629148716181359613101076546661939024168199299167706768461648394383977008830018098675020627904737792373456720619287322462144477917958867854817398012743360276120106277726749661014134317069136078913658527688967262809517783565235099102204360883265985828409777466420971577975076298982392379905215467694135440504235402438606758743125964504156848353998421557489952782964577626877228132702425870392436427920191659139526292513519054711160437696070011881921784198144748420137232687473435910813662654212315816627784564998677959799636639809092096752200614619838749578118275008678883737654098871148034748031554075095450137009277614375665631344630863307858558266462481897164907039267422939511432504986272882731051552613823842969587703584884848796790434159919106) (instOfNatNat (nat_lit 4660007552204762865550509663585725533387392961027890041836185908196338571794504529319863438459803938960325488908161427523857228340414470813066189061211853831614768026566838545347915908993687220489253106158787341080526501286910032057200698374179461312943146527103868453328269867522898261290084954028977317034636501698048893192892882342886184420694182187109996861354051513524529321572579815411235088215741509621586387269299990338594443669044724888639662670665316675939972837134901354477115037362689755913273020040624172779439175159072841846369593167491699265979414060029470995788540017711009181316377872478297391132636201515082212382886332622124029859582370738266851499645558362959232385774876678312669046141935158247012085267049509016649916550889858586859327887833542705187684643363138434798434548972677739628539520243357751924281707444691067855049294512494967732325820134982700097999908261559408103874389979695722718773940468128783352299107304741111508800072980476246434324119501516297407159727441060168825395780834251271291739093090501326720656357575086201652541405880825295835969830660671306152167920273328026499595808852990863719537770663790495624930859677886946468424385712021457303874879009435853786875822685858002430504629601866345869428091749214633072803849546287412421951330828376958748854869124971459714403767167133897486498290206375700887559736402203189693286900717275331849964518830920961032300553796091254643465204666644804760842201188505800219619543034198083484391537614029381804344968563139767037019346679970126791824897660158242314836078950897467279305314393827303957450653137211874780049251121397061803105591969710536615022392818078740622191505713793373805683295589417988537532902302576108119533842765222379999846079503941926895722615904463417213916077183286031745326519127395956553187686363217158369068889248039444421673038765733008486315318270212785628659425870077133227525381319574151392534264092304018549307814585120666762884289223349456737684987024084208017500318699338858664202122940341239309698881253045970751045401401080070378957250972914529633808830558327771336670319696705667238290048057458752914583305031205782099170463125065442682437615375393598319900839297684850454222426876047947328028886442905662223733685541271428311748899390412637045147946791953726419049746757799144776972765384708642443285463526164563629148716181359613101076546661939024168199299167706768461648394383977008830018098675020627904737792373456720619287322462144477917958867854817398012743360276120106277726749661014134317069136078913658527688967262809517783565235099102204360883265985828409777466420971577975076298982392379905215467694135440504235402438606758743125964504156848353998421557489952782964577626877228132702425870392436427920191659139526292513519054711160437696070011881921784198144748420137232687473435910813662654212315816627784564998677959799636639809092096752200614619838749578118275008678883737654098871148034748031554075095450137009277614375665631344630863307858558266462481897164907039267422939511432504986272882731051552613823842969587703584884848796790434159919106)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece367_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece367_q852_oai
