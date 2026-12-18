-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece229_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:40.83487+00:00
-- url     : https://prove2.me/submissions/008ace94-2fee-4ed5-ab4c-60920ee703e7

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
private theorem piece229_q852_oai : Chunk 7560773800 7561354944 :=
  certify 0x333989904d471baf55c32c07f9489f7a7c5a7627e02988c1dcbc5e33567323185700d986faa55b5d77b0f5169793cc303a8791c05ad52a30e6ba3b74f73834ae05e675cb099c2632ee3e84ff6b9e426248a180b4be5b207a4e61ed59490269418588e2279971d3aed6a955f364a0745014445e7afe6916e8108a056a4e3974b28eb2d4ba80f7ffe74d1dc9cf9204766030675a6830ffc3017a6421f0e7913b541292e9806d9a7eb8a10ab7c88730e672c346a6702a681908c361787097e13d0124cbff5d73fb68b0429d9ab81c93fac7754bd1cdbe4de40ad541eca54d3603a881cb0b877ff5d2cdae9c03328b00192abd49204c2ea6a796e05f38f405a0e2bf05d1d35239b24816fbb3eb65f3b28db955a16470adb5e1855524807897fc98cf8ab1ad21d9f0792b8b3a3a8e0611ae95e24873ceef405480ef9a2ec50b87b8607e031367cba2abf2d04f05f76bc6127a061e78a15a1b3b5248f5cf1c576deff320a9762e23c3362fd624151702b17fa7d3a3b0155640e63848e6b3fc2e675f690d8a074edaae3f7347e6a723e8d793850950a828cccbbc7ca5b1851403a499940b0945b8fe7edcab76a811c10c0bcdcc8a7b3ca6e07605c0615f3e119c12635234157d9659451d4f9a8735c69eb0bc0e472a78354704d03e971aec0049bc90c8cee36d62c1305c7025827a9b3011f2ff08205e90fb8278569e349772cfc074d8c567ec9db757c8b24c5e9cd0a44a2690c07698cb4ac9816638e1285f2b8e087edeb32c0d2e396bbaaf9c39d6081587b5ab5ac0a2371bd12f90e755379c4a45acebbcea747846f82dbef9e76bcd02a64355006e036199cb7c4b7adcd8840d24702a6e4f75ef1c5ea31f8189f6f41e6abe629b9c616196ee3a3b10d5d5a921f5fa149622b996afe4f85dcfbeda4f03b2cd5bbd70198471ee3a77ccae07a66ea3a31e53ada3bf3b058f388d89e4c9e627ce543915a2d33e93c0b427f1a8dbd45da9f6a40107f9d8441e614b0318ef5739a8ea9375a8a06d60471f1921b64e40b34dd8b176cde23dbb55a8ebfc575a9bb899baa5dca8499ca4c2e7ef12ae95b8a881e2c162784cbcbb62610258cb7f98c6c9e29606e155c16d7dcbf7a91140acc5c8e4a8897bdd85359f415c7e30f7aa908a03790d9e05247b1c8717c2ee392dd20eff72f8dcd78a059268c0a0a73b751e7bfa53d3a668624d5fffc180de509776f6828f4d3d0f222cd01be17f9970d6f61b3ecb32c4fd62f4679d140cefe26a4cafe87ca8eaa6a7f303381a6ad726e8fefaa10da3960af7e8331d31c6a2058acc0b073abd32df29600b071b566da92181541ca7610261e7aa146ae55e12cefbd5d5d2310b1a4caa5042ac7cd5afbd53d794c0b98665f0df6e465bf51c5bbd860c7744d7140dae5c046887d6d49e818be50f1c78e093a60c5beffea8a95a2fe76618154ae95cd1664f159f6bd483d30332995f21b44c5971f019e0a1b5c12b503e033c1436b8256a058c40ec692fa3bee63159757daad86a8285029ee5a64f52907e680b1ad6e6275b574403dbb54ce784e865cd892cadff66c213c6e1240be0240b0eb9d2901fee26dd1da68dcee717b1096142a4e69578333e1b5a906442881dcdcc7530690bb8c187af525afe01414fa48176018066b471de5609ead55a75f728a3d2c5035ddd550ad43834ef4d0e15248b554c0b78815e4ba96665c7f71038d2fb360adb4c702d52762fe08dab5fd0da86aba4dc508cd13393c596612944582aa399fa15eac0df4a6015ca5ed817f9cb2e12a85e755b57861a95492054ff83dc29090e88f3f89b5761b12a538b2ca6347957f52420b35765ebac89eca44f000617b59c35da597273b5050bce58a18ec0ebff5d3c111efc9c814d1a199dd385e115dffd5186df023f79193cec8f6b50ae57bb6bce88e0cc50c0c32a2c0c96855e3c6aebcc1edc9dacb1140521a49939ecae3487e060115779f86013b5106369bd82c298a8ff6a11c4567bc80a4789fe145ade0f14c0959b3033fe4761a751dc678f2df28bcaa364903164181da447b063c18c2fab4d489b22c00adaff0adb7a962b79254352554b85251beb80cf4ab1e54e1e834e9f0ee588ef81208c817a5815150c17199177fb6a949babc7605571155ab6b78d096d06b99ab17be4a445cd0175ba9cc2bb81969d1ca851faffc53d1ea4302bbf64c99cad487f36597caba204cc093787c0f4c28d4a93771e27856ddea1c7dc1caa06f7bf1600839667de207d53f136760557a4644c8f386c9571ed53c2513479741ccca8bdf4c8b8372f0baec0ff99f1ed4c0f1871742c0425ddf062538fdd9fdb009bd240e0d9423f7306af957e055294df53559ab6b79173f56aa2cf0c239032896274e1520d1d705a77cc8c2ce6a2530312c169d32e8d669cc001bbffff97a4fae81d7d34f488c700e15b56a15ec6a5c668e58118b808327a3b73faf0ccd032b668e1962e0be21f238018e5d24a142c6c48584903f3f687d48ba8a274f79204df10a923731e1da3d74b00e70b41ed1cb272996180dc6dd5e7de1135794101234e5ae2290650f40e3812a2a433af8c66e2143c9035bfb24b1ef419fcad8a01cc92777ca697844fa47015333dbe5ed46025b82055c9b5cdcc28b4f90f4701d4b7becf7619e176f23817a13863aeca003f2b0c0a416af0d664fb7ab78603dc7b17a5b393da83d140c7acc27d290303cf16280288bb0ffb7f9818790c0668b45f151576d9de8136529559e854bd8341033af8810747dddee96180ef0d61aaa5295b46c1019fee51f14c66c6ed82022e677c29bb7e80ef403a8144e1a913190ab9196005c604bde090aff6f40800c68005a7fff87fff5800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7560773800) (instOfNatNat (nat_lit 7560773800))) (@OfNat.ofNat Nat (nat_lit 7561354944) (instOfNatNat (nat_lit 7561354944))) (@OfNat.ofNat Nat (nat_lit 187797289373680778817009750793640523068139603929537565104338160609727258332666900385320277721513490393441477148716959361614098792653657074655432309765041657926143616507376642555641829268582377005427657535354473299276543086305996386050423028117046553225525252033846520359927567412279440230281833188497493735506587185695568975796159359112466250225583662586863382011480903881069490133487736541343964774687649624535550902702116908312909863299548598011879863161249417338521327883390175047693556642244199062358235427195834909109270415073112643126857350014479957658564525659017728357096341011618379195409342388176764313165714321853777908187417719616193566556172356165111087753330010644839405189167762615562917134852469632870660508494522443341499755825839156838286210446411722806542643842043904185040677874185130312532846609611209944640504787146075575494652953569668880545278135913802710019731244414824289731589788832982992453064893913972207997053371738839245722088815774374232743420879294770450052744228288503220239854502399941266316642950157179119484424910964276870585128613961405338837911634246049744039256779734084358941141543764806136694245411132740783800118116725585322213674688589335703360265925568762804804819487386251836313490422728253839222586992487181160704401798154615831204060582924699031942125014666725054769367682256747018590109214438563470025025255013769749914525537234297586280999709788437577212694738047400389307993296142141255279384569847319322177703116923844068502394077246395274856362905539947587767258553386149095978435362266990208738074291734980678287514338385719058406178772201940356643899448098731646893273467997384513000253437041048275976558212428638462328754700811969723470766614509642284578131010410862451367469730849736059779636382752153082121097714552114053184796521457009720367536103985112476853340557096214353990279140133577294958666122847015591582697539827776520133499862799173949068901386715271733784623124109378169337028039880296341231211774389587016169791281932287878680186503730400440186423294446837139305336341821708473413576645376274942310011023525039469819912357159014536974304673903840779652307877713911076859280654216995774062599951949842283091475711890027339787213871919114834886799475989195066733614771981522084438864956379799759332359229773461996676100303179149394065971319191771607835549301712671478488704325141662129073582400009562652906751899781917314285164412681789175602522638451506566076317449196644601971442562581972306453732372209844161626609102887462378708992002424230800102095384680606785514599415160908004084760688950074483207544261930672186044017496575598804412436199372776818842077244092301081013385349309430387180820620620766735318623954296417174806658040861510211214627147363045723502659815717107844265691145643698856577012359121750595876526806572878666877142126027841541434858636866593411798404990386879157556308782324742653521944236413937570554310958270365486702685146663820818994211880734764553020369433380075651987063835661429478921592035990151983147823084358449669163548975591278024524501735012004362601610761758100031082585481398905109325427048906263260803064283083752398770219668624547016163545309286930456587870565192207876108996559032651061514820851467257655551871340574207741810631832274198926890103800389849220771367731120231359780231075096115775800805595384990578636160171849679421056602611376004695576822997564221411999223952899168526718201624324416193293509973620532910963564003636772065502191955062186683408237895041452828750951696628181617520439204052654672563681014623282208601910170241843595221667452826550172989426013524706663653850110790225267473408194142728387369936517817321129173424970868985047296317915947411636603545296162792120128503124656358093926209408884339558339789214227114732091780849263739542746307400407740637374058926158991717709680418095676622228474781073095175534669638457334809827962095060908843896417695387211803213078804919194489904434010846470355393424418013077365186988488960883133259605270729102893033910102910009853450260757655889277522915914604802142193010669571910493959859175595244756699268895740879218187934593777012291190855684426443831849057155632906789501196285613758284066178350044784029118961987068787829270644467560515582295422753781360185965410958821843593700782434575466801188112864863111073806411858009759597847112496722713173130872239317020816751457178877758827965416824628384035782889810599678376571616186945141526329025413525681874727918206794172611969870515515403606337860097344745281057935338756136299918787341716504708324750914824658449914902829983648545699254268469232417484034589544059939675020760380002312258797054546643818118988620317985516042536786223535254055032081783612511982025220484355489681285990619519333883207630853674536550729344610522066974822926631459786237698510133160507012132992356632657674395987428942361035723305010348253377179827953477757727333277511629044729774081) (instOfNatNat (nat_lit 187797289373680778817009750793640523068139603929537565104338160609727258332666900385320277721513490393441477148716959361614098792653657074655432309765041657926143616507376642555641829268582377005427657535354473299276543086305996386050423028117046553225525252033846520359927567412279440230281833188497493735506587185695568975796159359112466250225583662586863382011480903881069490133487736541343964774687649624535550902702116908312909863299548598011879863161249417338521327883390175047693556642244199062358235427195834909109270415073112643126857350014479957658564525659017728357096341011618379195409342388176764313165714321853777908187417719616193566556172356165111087753330010644839405189167762615562917134852469632870660508494522443341499755825839156838286210446411722806542643842043904185040677874185130312532846609611209944640504787146075575494652953569668880545278135913802710019731244414824289731589788832982992453064893913972207997053371738839245722088815774374232743420879294770450052744228288503220239854502399941266316642950157179119484424910964276870585128613961405338837911634246049744039256779734084358941141543764806136694245411132740783800118116725585322213674688589335703360265925568762804804819487386251836313490422728253839222586992487181160704401798154615831204060582924699031942125014666725054769367682256747018590109214438563470025025255013769749914525537234297586280999709788437577212694738047400389307993296142141255279384569847319322177703116923844068502394077246395274856362905539947587767258553386149095978435362266990208738074291734980678287514338385719058406178772201940356643899448098731646893273467997384513000253437041048275976558212428638462328754700811969723470766614509642284578131010410862451367469730849736059779636382752153082121097714552114053184796521457009720367536103985112476853340557096214353990279140133577294958666122847015591582697539827776520133499862799173949068901386715271733784623124109378169337028039880296341231211774389587016169791281932287878680186503730400440186423294446837139305336341821708473413576645376274942310011023525039469819912357159014536974304673903840779652307877713911076859280654216995774062599951949842283091475711890027339787213871919114834886799475989195066733614771981522084438864956379799759332359229773461996676100303179149394065971319191771607835549301712671478488704325141662129073582400009562652906751899781917314285164412681789175602522638451506566076317449196644601971442562581972306453732372209844161626609102887462378708992002424230800102095384680606785514599415160908004084760688950074483207544261930672186044017496575598804412436199372776818842077244092301081013385349309430387180820620620766735318623954296417174806658040861510211214627147363045723502659815717107844265691145643698856577012359121750595876526806572878666877142126027841541434858636866593411798404990386879157556308782324742653521944236413937570554310958270365486702685146663820818994211880734764553020369433380075651987063835661429478921592035990151983147823084358449669163548975591278024524501735012004362601610761758100031082585481398905109325427048906263260803064283083752398770219668624547016163545309286930456587870565192207876108996559032651061514820851467257655551871340574207741810631832274198926890103800389849220771367731120231359780231075096115775800805595384990578636160171849679421056602611376004695576822997564221411999223952899168526718201624324416193293509973620532910963564003636772065502191955062186683408237895041452828750951696628181617520439204052654672563681014623282208601910170241843595221667452826550172989426013524706663653850110790225267473408194142728387369936517817321129173424970868985047296317915947411636603545296162792120128503124656358093926209408884339558339789214227114732091780849263739542746307400407740637374058926158991717709680418095676622228474781073095175534669638457334809827962095060908843896417695387211803213078804919194489904434010846470355393424418013077365186988488960883133259605270729102893033910102910009853450260757655889277522915914604802142193010669571910493959859175595244756699268895740879218187934593777012291190855684426443831849057155632906789501196285613758284066178350044784029118961987068787829270644467560515582295422753781360185965410958821843593700782434575466801188112864863111073806411858009759597847112496722713173130872239317020816751457178877758827965416824628384035782889810599678376571616186945141526329025413525681874727918206794172611969870515515403606337860097344745281057935338756136299918787341716504708324750914824658449914902829983648545699254268469232417484034589544059939675020760380002312258797054546643818118988620317985516042536786223535254055032081783612511982025220484355489681285990619519333883207630853674536550729344610522066974822926631459786237698510133160507012132992356632657674395987428942361035723305010348253377179827953477757727333277511629044729774081)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece229_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece229_q852_oai
