-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece182_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:58.951085+00:00
-- url     : https://prove2.me/submissions/f70a9495-7d43-438a-b74f-6bf17ae26da7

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
private theorem piece182_q852_oai : Chunk 3819861576 3820119536 :=
  certify 0xbbb1ada035b374846ec702c6c5bc0be2ed84c6e8a069ce7b9f079a2e3737140f034eea7f712f25e2860319e49de1d2129b3c314031208b269831e4a76069d6ce8ac10c4f92dc301d45e2e030fa9a3d682015ec57c44454817af407d51066ffea9a82f98605a1367f0f0ff698d143038b4208f24317b5ee8204a1cf839d0978cb4f403d51e44f2ea46b4ee081f6349f06f8da4a33d010c29aa378f1a3951f81378c214e0f4d0f986f34d018e48250fbe54226e82024932c65778af16929733408c2342bdb71295df7e01b7dd8a69fa56ac67514b01e4686a9300b33a2e820465c3646bf79ce281134b0317aea7b595ae3f9d812f699aaa846928e19c32c0652fc774c3542de17e02d185952ae15a27fd25240c53bdd3c6faa12a76039c19b33de6ed23dc6c7020ffaf93c158402d7a0354acd9deee0ef24e5470051d677ba19d3ca7201fb6237f3d87c43e2747033a6c71e551fb6205087ab46ea8aabab504098cc4fff6c8bc5276033fd495ef5a5dedd4c3014df1d8731d6e5f720654e3d9f74b6d1764d140350c759e26f9c7c9bf57d6ae04987078346095053afdfb353d57f3446168b8a00244c16e7a1f167e244dcf5400772369c2e80d06dfb206ffda9fea0653752d4f024a055163d3b0d9e6618046d2a1bb569b24a20ad2d103332183bc6bf5ddb785b2b6c2553112698154901abf903c634c20d89f805cc27967d32f97738e7d655c0239f67776f836e6de1fa61338d2a7de521d6b340b1197d7af4d540f7e0807eb12d49deac7887520a74c06191619bef3bbc6de4cd53cbe864c94cc2bd2402ea5296b4540a40a7e0082180d635f1030570801530096ddd2bed73d669e1f73632af3946cb3c0c700d2556ccf4da959dd8012cbb1a419df4a43dc1d7d501b193b76ab1c0769e34b87ad6a3cc6f09dcd4b0084a4d671e1b5a9b80690477e3ec6860df0b585d5c0b76591f4aaeb987a2641af0014e300089fc901f240f6fdfbf22c07a00e91a072dd946ccae5fd4d5408e2dae617379365ed092453a8e52d34ad05240c5edfc46d4188f67601d958e49fcd25370085e3d540a1477be1d2ae9872f2b749f8ec4e187e4352c01cbd7d0998f9b5f5e801d22f802572915a6235c5102408c8be2314ee69ce1f1bac5bf63a211bf4700cbd776fdd0f714e7a0135553c98062073d1e1ab5301c1524be5cf93e69cc00803ffffd07db29b5a985c4c3c9f3408efd476565c4ca97a166680d72880b9ef06cc5768dcd01b98dc79acd0a9917e339a02fc56f254d003166b71408017d801498000c80009800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3819861576) (instOfNatNat (nat_lit 3819861576))) (@OfNat.ofNat Nat (nat_lit 3820119536) (instOfNatNat (nat_lit 3820119536))) (@OfNat.ofNat Nat (nat_lit 9061877179654781809882907821391972185404051670051620921241893071127672650694339583523094092849285217233722191145917289259474183584673186373186487722439252212864658870075933707187495087105088583374384002749015365678465007250751377446386969669964429002239287909710955132324614362606900186495568497710341332723797753234994260856200476390728263125028689307081188355341944159563767044287470586125470941562510281937429532723484491479098446377042206684402264489144680582290434984494277068036217554678178006574673524583686234773285216336814541817855651448400500315587988511199772000550765495874266579596049738531800708177438672250442495876965355219549794679396017335316811473260051723775816687449972848823098978103185484855070648329398483837886935503912222798346083963171878546339596213308406428501055003563597884801060768609197298104362494120021639427275254539019395301309583507897136794606230558917660824714354886522019841118296521986463291415873235858713914723830390705135239656245844796023363702215883745538755236771403189650884951572275073471270044135430958522225260410864684063345411976250118753499375034885414115691614981757912296785970214848822463655220400860464183105671212351467863140908838693182775417571489975802210407353529743970981351039069565079591047631088695831255983166113049319905045650983267644625267268651972011216146964400231994564904439691467151871817397543476107132832166897140753758112090494561137259847700524483084948961637982341569697443139904247985687013086677904714969331330461718988243490829548494745558472739481430742200013482525947828936612275966599947255788790030493352005863894415172537514225997007429681687838261333652141942130645873935734860651810052462037400973008387815664468058739412459894330879785880796204509253441110873440284027699934139172262406807757615972905643629872669305108199479671142119198603490176651603044912306741228091368989116884324255333702230453075077917993698527424567946845303049615288094843990259609181820559051719343201029242076032774460474101395588670791800393079924910944508955465578173140503814064812543746635219222443703977012169114844074261083908401966076407431960727156163455052758402212810724239099310822341211917153964003923077022405777574414617638901627994444131528786149165479630471168) (instOfNatNat (nat_lit 9061877179654781809882907821391972185404051670051620921241893071127672650694339583523094092849285217233722191145917289259474183584673186373186487722439252212864658870075933707187495087105088583374384002749015365678465007250751377446386969669964429002239287909710955132324614362606900186495568497710341332723797753234994260856200476390728263125028689307081188355341944159563767044287470586125470941562510281937429532723484491479098446377042206684402264489144680582290434984494277068036217554678178006574673524583686234773285216336814541817855651448400500315587988511199772000550765495874266579596049738531800708177438672250442495876965355219549794679396017335316811473260051723775816687449972848823098978103185484855070648329398483837886935503912222798346083963171878546339596213308406428501055003563597884801060768609197298104362494120021639427275254539019395301309583507897136794606230558917660824714354886522019841118296521986463291415873235858713914723830390705135239656245844796023363702215883745538755236771403189650884951572275073471270044135430958522225260410864684063345411976250118753499375034885414115691614981757912296785970214848822463655220400860464183105671212351467863140908838693182775417571489975802210407353529743970981351039069565079591047631088695831255983166113049319905045650983267644625267268651972011216146964400231994564904439691467151871817397543476107132832166897140753758112090494561137259847700524483084948961637982341569697443139904247985687013086677904714969331330461718988243490829548494745558472739481430742200013482525947828936612275966599947255788790030493352005863894415172537514225997007429681687838261333652141942130645873935734860651810052462037400973008387815664468058739412459894330879785880796204509253441110873440284027699934139172262406807757615972905643629872669305108199479671142119198603490176651603044912306741228091368989116884324255333702230453075077917993698527424567946845303049615288094843990259609181820559051719343201029242076032774460474101395588670791800393079924910944508955465578173140503814064812543746635219222443703977012169114844074261083908401966076407431960727156163455052758402212810724239099310822341211917153964003923077022405777574414617638901627994444131528786149165479630471168)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece182_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece182_q852_oai
