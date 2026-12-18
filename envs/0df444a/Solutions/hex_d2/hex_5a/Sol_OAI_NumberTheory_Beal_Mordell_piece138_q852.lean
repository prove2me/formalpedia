-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece138_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:28.015657+00:00
-- url     : https://prove2.me/submissions/bed594a4-ab51-4edf-8534-a8a82b9a3cfd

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
private theorem piece138_q852_oai : Chunk 3810732552 3811027324 :=
  certify 0xc881c30fb5df651e84ecb0380caf41a2784fa07a06ba7226e259b129574303b5076bd83a980fe7a07100d4671e51f556b9b240e2643812a1f4ea7de80ff67d52e9ec499844a94d01e93c6c67b073d9b8098d8dde28d300a9e22c903ef3bc4529d0626b7a0662f6b298f09a600a4d240cebe47670a7dcb2e7e0540569121386a67d569f34039216835014544e27e01db6ec61aab04d0cccf4b02370ee3a367e316468205243dbe63bdaa38a848134087456804d69825326081536fda517ad5be00dd1c0e971f2afb82f4ce76047b1544e73e5233615bf340201ebf6be1f24d3d7e02937bae32779c67fd9d2401e4ced7f119c92b27e0400273fffff8721bfd09fa5c87293240933621627a98160100d960423f524d29efc78d42ff340600251a6be5be4ecafb9604f210a9cfb2c82c2fb14b02f2eaa5c356200095b39203892d02a7f0a9d82d574b02350e9b23d8c817bf2f92057a1c65eae38ca9d92c7030fca4774a3942f41063806d578b8cf6450f3d5c50279dbae21eec6e2fd863806e3669098a5c1b45fc502d5c61052eb06d28c58a046427bf4e841008bd040c64c85ee437fa033e860623a765a2c749f97dc3021b564a28b2a2b9ebe181be4b81026655222afc0a25c4eaf4fd64a152d389e034e259b86202c235bf02f08a893f4e05c1eab1d9a057ace396e9af0a85bf00ed6c9682c830d7bee392045f1897669d72a18899cb026b15471551930e318204772ef17db80286ce561340a504e1b592625e05335540816b24e70659240a3d030bfaa3da949e80ed714286b304533dbc502b39f6ea1d9b87e3ba3920501e92900dd16e10234701967701b30577efa3c9d05aa0647b47bb5b837cae3ec3adc554332f511a004a681b2cb01c1f6f3152a410309feb18affc1be487ca9a04efd72509ae57e355c3019004ea55affea97082804aa04c4f217e6942acd3da16d3011df4f23730686680d8ea8e8b8b93edabd0267a1068b5e077cc04c59a05b2037f0bbc58df78c300e165384f024d780e0b0c88f26328a7750c4d02b6ae0b5cf72d619bfda1a878dec2fd08b2d340ab77d6f9be7c9ba63c248152a32499be414cdf4102ba913a4a40fb08992233aabb859498412ec97b70bfee86a291673cef0af91b5518a60309b7575f6d8e32e29e9a441e27917ae342eca2a32d2ff62e74ee87412676f1d4b06965a46a8246960714171c2322aac265a9073c32defe6d8e3815dfb0f91e992df46fc0835ae9f00d9bfc7040248151b3976d80d5f0b9410275f9b0db24e8eee569b3cabbda42e9738465a320a6148ec6b4d2c6470adca7c9d677a6057293e8abd9682d3c85116eccc60c6520f7f9604c005bc6b0c78bfeac302c60528550eadc184332a781466e429ae936894ed0c097d5855f4642265437f0567b722d8db5b12f716dddb37eeb64241ba0779f53e7e1dd6cae049de3a259311ac3d695db8e0b30906bc822811660447e76a04e2c6d1c0e15b252d753d63dd8e2810a0667d6115860dbd027c76f2b6f63e703ddb9204a19dc968691fac6f408e67273c060b25bcd119604f21914de9c74ec4f40801aa8007d7ffee7ffeb800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3810732552) (instOfNatNat (nat_lit 3810732552))) (@OfNat.ofNat Nat (nat_lit 3811027324) (instOfNatNat (nat_lit 3811027324))) (@OfNat.ofNat Nat (nat_lit 31014855190411008089713663507212001718555044137526231161054651656839240800966724490079564416918504075908237239392575205548325675238673218999526700319480545210827149964803441616012066275502786431026805400623868713412008367639844624237101385774170557192946538247604063197629184025039088555112527221017045887305818185434399751526529007201520852913395833306582243519662875657735915219673223947199885572819897923688246673042219911130084682207933377580937010857464194640918417210539361465460675053109642351494252547694562353626867811011085398941951055129329476821800645204514680767019819906704729868718098734748151508331404487832055690245292847486084390342107338763292416994377991081658295450088147630733504734239251069573127584341232146031833162902616731394559185847869990152185403358783386997348853437453831848482969609894385123904476402151448902867619147516532510869785605410259457911552520069557015021826887458913031106448063386924487515815404334192495084502304931082317833867032161269825658909666955683620611079953394149021221169790007972708871727741902004967525773175951132196507123686549969559837668265173058769357035610712063785911285860584979599909300728252981464479673114125680355642687586237364066151627201522055549994881279033108199758739206441635966181836347735354725709220774043137303330408066362206506906902739272641258239977024740507610178679063287768340452376631429105382102870463480634332833940683289256649518360291956426825259350246537064972547047576492955520351268219731440903340337323215984057021438984795835811312699575047034362750425011656836736485699400609833433668821336398721364374213266022434112800639294488283391869548240806800860465987692323874046283001967615789424427914541341152837589079869497357059352981827196882917164179093846466545674166490141085423511334118228482950249282378704446028930595642315180023165051668552348569337788208706520841721249602671532123275047100889022450858275574084054628271597466642013833225035438244459371768729862826010782937422200548516222842236092523066768079625135645768632492133443063585630730682599822555981594512399421268000039149613371217352478468485419323895943524214240073930745978426278060699228335220066132607532239110163264887906963694681286293336781858637139620886535066439997497377355626841381301486996199678642455460054553653445677241801098934323381840171356728703903108896963427845082776698835883488984845002674223878288491736472127853316807283388872553635816896826423103487403735544450041475363155631327031613978124009310791266607651672484365781460446052138890523554250275439256294280673927605295773082371734526804132133148307242616028943153677473453720025344415709680311315807430499961017444498756194960293980707487009208040212328523500611653423207359467611198482208025739264) (instOfNatNat (nat_lit 31014855190411008089713663507212001718555044137526231161054651656839240800966724490079564416918504075908237239392575205548325675238673218999526700319480545210827149964803441616012066275502786431026805400623868713412008367639844624237101385774170557192946538247604063197629184025039088555112527221017045887305818185434399751526529007201520852913395833306582243519662875657735915219673223947199885572819897923688246673042219911130084682207933377580937010857464194640918417210539361465460675053109642351494252547694562353626867811011085398941951055129329476821800645204514680767019819906704729868718098734748151508331404487832055690245292847486084390342107338763292416994377991081658295450088147630733504734239251069573127584341232146031833162902616731394559185847869990152185403358783386997348853437453831848482969609894385123904476402151448902867619147516532510869785605410259457911552520069557015021826887458913031106448063386924487515815404334192495084502304931082317833867032161269825658909666955683620611079953394149021221169790007972708871727741902004967525773175951132196507123686549969559837668265173058769357035610712063785911285860584979599909300728252981464479673114125680355642687586237364066151627201522055549994881279033108199758739206441635966181836347735354725709220774043137303330408066362206506906902739272641258239977024740507610178679063287768340452376631429105382102870463480634332833940683289256649518360291956426825259350246537064972547047576492955520351268219731440903340337323215984057021438984795835811312699575047034362750425011656836736485699400609833433668821336398721364374213266022434112800639294488283391869548240806800860465987692323874046283001967615789424427914541341152837589079869497357059352981827196882917164179093846466545674166490141085423511334118228482950249282378704446028930595642315180023165051668552348569337788208706520841721249602671532123275047100889022450858275574084054628271597466642013833225035438244459371768729862826010782937422200548516222842236092523066768079625135645768632492133443063585630730682599822555981594512399421268000039149613371217352478468485419323895943524214240073930745978426278060699228335220066132607532239110163264887906963694681286293336781858637139620886535066439997497377355626841381301486996199678642455460054553653445677241801098934323381840171356728703903108896963427845082776698835883488984845002674223878288491736472127853316807283388872553635816896826423103487403735544450041475363155631327031613978124009310791266607651672484365781460446052138890523554250275439256294280673927605295773082371734526804132133148307242616028943153677473453720025344415709680311315807430499961017444498756194960293980707487009208040212328523500611653423207359467611198482208025739264)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece138_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece138_q852_oai
