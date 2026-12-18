-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece259_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:15.949234+00:00
-- url     : https://prove2.me/submissions/78548e82-7d5c-44d6-8043-0f0ef0a32dff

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
private theorem piece259_q852_oai : Chunk 7578211648 7579436220 :=
  certify 0x4406d1979fc32a5aa623812203c803154c64ec7f1c0e71480f42b321be212281d91b89d127777da6251c025d6c4e249332fbea860329a51bc1cca9c50c54700c683db40dbae939e923801e1cf8dce6d90408a71c05254425a08ae44228d8e0718d70784a683f82944701b5333cb7b05cdc755e9204a12a68d9e290e42cc32403c8749ffddf8c8abea8e03f4a7d856f8ccae1a04702541eaf4fe8392fb792381930b90e4d0b50a9cb0c024e41063f2c4f544368e054a85d00fbcf8607bd140a026ca03ffbeaa45a28e0368c5d7a2e6215aadc5240cdb80e45aabdab8620807279d9fcd0de72fd3f1c0bf338d6beda455ff478e00ea871a4f9b72ba54847030d303ff971b833b5be380582cd10a1622ba7ce31c0502bb9f41a7f31d35a8e005aee38ccfba562f1040954c0869a43a9aed8c6480eddbe8c6f33019a3d02b4ff61e591b0bceea1813a54767cb47e4957851c08003a7ffff92a75a7d31d64c9b586030b30d016597dfaa7521340b8f3ebfe4fec73368ed9602e0ffd4c96346cb430f24027142c0454701e4181e48066b52e15b95978cee91c03063eda8bbf69c5c98604fa798cf92712b3e04f2405241df5f0652eccbb269602c61a363174cd82b7e4cb03533b33062884b308f692008357c4bc99c13f6b1470180d7e9653ab404d97f6580d2cc510b7e0b7b795f1c0c94bc6978321a3ba0e2803f10e1e57d4cebde511c0a6415c72ddc2ef824a8e00309ce2b9f241394ec301d89cb3d2709ac2d4f29206edb78c8165262dc371400bd74dbf5f41c6dde78e011a1376a1e5ae56605c702157db1e5752de75c0638101fa6a44780700fa04c902bfb87eb653a0e8ddf817670e07e7ca0363fdd1c0c0946cd6d67f51cb238e0185145c4c2847515e7c7020c751f825a70fa0018a02ee49af958927bf0af1408b2d5673983c8b3e862814e3216a3ef4f08794100d0ba15a40f6c6d86e63810cc57b15b55dbfba8b1c02aeac7dcccdec0ad38604aa5e843f7a8afdbf040af19f57124fbdc03b860241b1a39f86d47aa1d1409b625e31b61ef722d228100124fffffb055c0a61459de40a632c024a04c06d08803076071b18d77cbf4960b93c70221f6e30df96662909fa5802f9a4bdaf6215c83f349013c0d005aef128b0f72380ad178e4f3d474863fb4901479cb53a788d9a5d72920120c981cff967907e914041f91f386e1425b888604f42acdedf293d65bfc700d2c57c5d05c885f4a180c924b9158e9e5a6ec08009a8002c8001680012800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7578211648) (instOfNatNat (nat_lit 7578211648))) (@OfNat.ofNat Nat (nat_lit 7579436220) (instOfNatNat (nat_lit 7579436220))) (@OfNat.ofNat Nat (nat_lit 35955664750101794461803589926964104585241508106319537576896777295177534797025666983897482601416488237798487386858194812868681345824960780062806659702938512359568832854534310466566290097460289032061528598676922465884090084515584964442836732537462049034107276234008554073858718975140960432773998666110822707084431093698683606477448765372087195783979099899761497208244491589304029899977412116046852331454299953266480088163534574169302616379457294396131001899068694266617374572943897875526643890900133439352434169060522874003348039240885848429281469240247565812279740329647872687706287879087336082433715110692008510438275812943198912512526948359758071712004086604951057717933798414435541509686816062313145388029598799060835445141554876356977289081264681443476830835829152034211754071831204028421981477060668816778180429904312652799449991017450795205488509247735872849152130340540910485680174942848931922422688763942836500029975915271183513319657982806662727412728604890346159898102729094511581685059750223975734193780845504567239786372214738507815145055123104402089634388281554838310455332044970025931030800323253890118478115323297924477558536300438251972922413269169459637714912143175046357256204432914077929322087252629682819840602221451277933369898088126350011391533011858488692724607930229537667112698367431245146397653370193526889664476591748057528806825998681071582757303918126622559928068922271805673716817038125625505882146255450781724394957658931438720498943297254987075668295696424118503288524555842812096982427922294909630514813655343890815107368940393191188897554490393469803240393851684612235710124303290696536672320138878831017681833331115052185009865413814459408399085960464317709363426304901359174965770977866492636972576958958418221044797888798326451957195521764403475476838536913042402348852113429830192176103803193644838584937019810283190478314037900666947670646244669141472269422028795853039478122413648407116798387217230265108353597603134363928772075604838103520004488405933331368229218440903762753683540049644475906939121346593229863224523110190729195905580894219043986501226393064664319133608252291051187278667601494483777515714629961485979757006657663870728220962915121765266489345) (instOfNatNat (nat_lit 35955664750101794461803589926964104585241508106319537576896777295177534797025666983897482601416488237798487386858194812868681345824960780062806659702938512359568832854534310466566290097460289032061528598676922465884090084515584964442836732537462049034107276234008554073858718975140960432773998666110822707084431093698683606477448765372087195783979099899761497208244491589304029899977412116046852331454299953266480088163534574169302616379457294396131001899068694266617374572943897875526643890900133439352434169060522874003348039240885848429281469240247565812279740329647872687706287879087336082433715110692008510438275812943198912512526948359758071712004086604951057717933798414435541509686816062313145388029598799060835445141554876356977289081264681443476830835829152034211754071831204028421981477060668816778180429904312652799449991017450795205488509247735872849152130340540910485680174942848931922422688763942836500029975915271183513319657982806662727412728604890346159898102729094511581685059750223975734193780845504567239786372214738507815145055123104402089634388281554838310455332044970025931030800323253890118478115323297924477558536300438251972922413269169459637714912143175046357256204432914077929322087252629682819840602221451277933369898088126350011391533011858488692724607930229537667112698367431245146397653370193526889664476591748057528806825998681071582757303918126622559928068922271805673716817038125625505882146255450781724394957658931438720498943297254987075668295696424118503288524555842812096982427922294909630514813655343890815107368940393191188897554490393469803240393851684612235710124303290696536672320138878831017681833331115052185009865413814459408399085960464317709363426304901359174965770977866492636972576958958418221044797888798326451957195521764403475476838536913042402348852113429830192176103803193644838584937019810283190478314037900666947670646244669141472269422028795853039478122413648407116798387217230265108353597603134363928772075604838103520004488405933331368229218440903762753683540049644475906939121346593229863224523110190729195905580894219043986501226393064664319133608252291051187278667601494483777515714629961485979757006657663870728220962915121765266489345)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece259_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece259_q852_oai
