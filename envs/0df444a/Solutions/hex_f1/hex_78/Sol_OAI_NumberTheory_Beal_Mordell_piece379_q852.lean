-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece379_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:38.295704+00:00
-- url     : https://prove2.me/submissions/66827725-9afb-4661-954f-f248e773b2b9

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
private theorem piece379_q852_oai : Chunk 15053632356 15058343332 :=
  certify 0x300006fffff000c8fffff4af79c3eaf5314c7ba72c03df8922e5e2c20fc8ce4807aca66612c6e013ff052c02e7562fe1825f2881f2481807688e5dd5848652b12c0c753d1ab0d888497e0a480453c0845f77c813a46c9038642578c964ecf57a03b0584ab57adb9ebb02b30587e23189a875cb9205aa81fc3cc10f00fc2470248f4cc9de2088933ca3819635a8b8b23075ecb51c0a388c40678d916b192281f3e080ec92bd0a41b0c08cf889fc38626175b58e01a45564fc2962a8af40ce791706e5e42464f86074db4d1f896fa2a4f40a9d0e24ee3b5cb87606fb9f45d73fc25919040c03503993676c28ff64a68122a2852b9ad44af941024a0bc0512de2e5823f39a0736f425cda2c4e2e403a7194137bcf22c5e8158ddf2825d30a7e7594900b829306de7825c2b7c9204683b261af4a779af4050373e591969b4f22f8e06006f808ddee5fb7030dbb2990f605c29f88a00d16638d9d4bbd0e40d85ba972ee83a6605ab7ae87ceab884bb031239a2224d1b9ad7b0be78149f74c9fd57bb5d970c0196857e8fb3c688086a48088185caf7f71b41153b53c0eb8928e5a5c1987445836a63ee5303503571ac8a526004581f807c1a2483c9cfa5d04103ae05e592b2f81973a22a6b5af80996b4fc0cb50b3c982c9681c0e49851d28ae891569cb57528d19b5a5fa8b368cdf49032d42cf260b259bf0e7eebc55064d13859240d28a02c6edac38e30bcc9fb77bc0889d69e628939272a76d02dcff1d2664792681aceb7adf039ea34e691233a8bf2e25a7f5b92065cbb746fff0ed7bb01a7f2e86af9f0d43b5e6581833384d28ad0535efc0e06754aafe25ac48342481e3e4e18f8feca9c44c12e75bed2a23fe631d8db4f685a84d8ee45c9f5f99e9efba15c0df20eb72ca8041a7d596e465df5468b9e34501efd934e7abdb661e8206d1405e83e2e6f835bdd895780069c24a6522b3ee197a9589ac60cf2ebf1e1a483c3ad5c0f2e6315719c0326df59e6631c5982c2d56d47340a4349da9e8eca5e06081d2aa9b18e8be7016a0b90f5e2122670e7a00e99c3051423440b6b77afc6076f15c7b9a450f7fcbed942058b31d5fdaa08ef711350c0d9956ed86c2f6e20c51cd98f38ff8ed903c59112ea52f33db7eeb5eacf36378ceea34500f02c28686551ab87a0672accc21614af031ab433e58f96fd7206356867cb1f2dfae409f494f31f2f6d4a1486067e4edd822f2473130089465a4cb81a2fe1661720265a5a9768b9a25ebc5cb28e815a96c0c19833bd5232846dfe64eda08873884e9e6fcb53ba4342336e41b9df15dcb54796a84935a6c5151065db5502bd6cb5bc536d4e71fac528046f10899990c30200195ffffe00199ffffe92637dd7f291b6bdb6381e7a0991c3abba36ec0f4b9ae542d5e73f0dcc96049d4152f279d6ede201d340bacf517c3f2338f615b9605d3126e30e20db3cd43240f9246a53ce1e0a3ee3a4814b034021d71a9a9290c05d4e0e3f30cede7b7e281ae84187c2a3c9b390221abdf5d7b3126edbae5812279e22ddcd81c0e50c0d285e84b3fd51d063b8e0696dc3c336461236447240b7b206e8ae49cf0746a481d207e339e0cbce73f0c080068800507fffa7fff4800017ffff8000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15053632356) (instOfNatNat (nat_lit 15053632356))) (@OfNat.ofNat Nat (nat_lit 15058343332) (instOfNatNat (nat_lit 15058343332))) (@OfNat.ofNat Nat (nat_lit 3054370909439223408656760593509034479238325818447725706066004903237789827190563968902942289013157258153863638330148956881248515971028177448126631602063300698556587891684935452952281230158590572913676279846432391752417993885209361234123385105212746084911446843225294734243873066285078174988279671497754051587765454370515239873554372241101054386326178860306370400356863329510844234687773192022314310817006922399359893565917662103964481623487241021521498921206245735977207772174214194026301573308030690348540180801345364253341501262494187499218005219325938734535736389669947766969666218443347973035425979561149265352250367793904912032620075557674322394578223841102208077145958977028738688376077785215581702483204197327207332441881741391492232916529971720289601870805072500703643560735647067154906256901565663618180690481726298239481708429471419945661633967604886387612406723554538519786564332811957152846147146569621040619814529687072378628071613709609266647784300184234234539071350419286149528367399393621112011028211260482890657421598617417155961792175163711913423435931811454898095545051825007879982513400645039752894949514034192853641652946897909385194460544869344552039885768524509056054906598048559734057919564820167193172529975220897816964477093506943682172750958826865762871365048347598482119551362118441144984132563451876686994408054086937627572706383835151061101367655476038364985751710689700449166507292312112548475467205471367179054668809015470799110720913434688860325538348417914360347499046435744836045830371787453986908573493254095989775783813936521309606701231578910642090493161873620064561782179962918935873371329763595900056420751676007164482176052966690783322680918681249231514372010342558796840814000252575352294240222379690912109388597048015007376426239509149021181621512787547793758925163305308216909395394061587777582309527665721477549717952699197242822586928520478790682152947599520013887121149228084496228129519034641445685021180482685709620244165849781533884041114985726549469703557734876918197364394879393792128699465071025192495110474537782264655331460485662036611819917676609346960071219096085679377940856160413828444078026342430930508646992906309207674757552181924195510753984499409367206155476292079805726853123624568793223565970926083185526803703765008254823189402802695527972531292620887802736718569861546636139276524053237401464105424293613291524194630413216654980424573893169725460061008500376896578142347652414464891715167224178716783136910732673329342275156203134000596647222719447165459247170872780136585335183589710275927545382179999076414676656458375460094842461101170028619632075609724345185562133352457647599757179177436360594130750568277227216341632228301126738501888460952194658148654599290940265102595533847265805604001616770666348857610733015926660080922827255447555) (instOfNatNat (nat_lit 3054370909439223408656760593509034479238325818447725706066004903237789827190563968902942289013157258153863638330148956881248515971028177448126631602063300698556587891684935452952281230158590572913676279846432391752417993885209361234123385105212746084911446843225294734243873066285078174988279671497754051587765454370515239873554372241101054386326178860306370400356863329510844234687773192022314310817006922399359893565917662103964481623487241021521498921206245735977207772174214194026301573308030690348540180801345364253341501262494187499218005219325938734535736389669947766969666218443347973035425979561149265352250367793904912032620075557674322394578223841102208077145958977028738688376077785215581702483204197327207332441881741391492232916529971720289601870805072500703643560735647067154906256901565663618180690481726298239481708429471419945661633967604886387612406723554538519786564332811957152846147146569621040619814529687072378628071613709609266647784300184234234539071350419286149528367399393621112011028211260482890657421598617417155961792175163711913423435931811454898095545051825007879982513400645039752894949514034192853641652946897909385194460544869344552039885768524509056054906598048559734057919564820167193172529975220897816964477093506943682172750958826865762871365048347598482119551362118441144984132563451876686994408054086937627572706383835151061101367655476038364985751710689700449166507292312112548475467205471367179054668809015470799110720913434688860325538348417914360347499046435744836045830371787453986908573493254095989775783813936521309606701231578910642090493161873620064561782179962918935873371329763595900056420751676007164482176052966690783322680918681249231514372010342558796840814000252575352294240222379690912109388597048015007376426239509149021181621512787547793758925163305308216909395394061587777582309527665721477549717952699197242822586928520478790682152947599520013887121149228084496228129519034641445685021180482685709620244165849781533884041114985726549469703557734876918197364394879393792128699465071025192495110474537782264655331460485662036611819917676609346960071219096085679377940856160413828444078026342430930508646992906309207674757552181924195510753984499409367206155476292079805726853123624568793223565970926083185526803703765008254823189402802695527972531292620887802736718569861546636139276524053237401464105424293613291524194630413216654980424573893169725460061008500376896578142347652414464891715167224178716783136910732673329342275156203134000596647222719447165459247170872780136585335183589710275927545382179999076414676656458375460094842461101170028619632075609724345185562133352457647599757179177436360594130750568277227216341632228301126738501888460952194658148654599290940265102595533847265805604001616770666348857610733015926660080922827255447555)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece379_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece379_q852_oai
