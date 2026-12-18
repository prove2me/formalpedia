-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece208_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:31:53.938331+00:00
-- url     : https://prove2.me/submissions/b7945a16-b486-4e6b-b3ac-787fe3a70a8e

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
private theorem piece208_q852_oai : Chunk 7545723772 7546983804 :=
  certify 0xcc89ed1566ea2a0630409956929021e5ef7698605675070d5fde1f9c91bc4f031fd50e16f0dc5321f8142ef38922f23b439ee9d3c0ca63934ef2b9e99c8137b77dbd0c22ee4ec0a2ee66c88e523396ee496058f20983bb3cf0a8f4005b39e04d7beeda813d4c33b8d45d65b90238449a3caf41f872065dafea431683cce40baecc342f5e0ba37604c431a1cf58ad96f14300d7b9771bc7ac1087a04f8434dc69085ed40a126fdccf1b9091f7e04e200784bdc2548a291407718768992398ac6162813583c89819b8b934bb1c0a7bc6cb07cbcc05eba2811c159a86f775ae636450207cc4b1da70a1ff15e38115475b69a7a5dce0410289be610bf9deb328889205b1bebf41c71ef2fbb4702b748f1dc50c937b4f8a0421fc12fd874b9203f023688111e30fba6aa06920697ee01ae2f915503f0206f8c868b222702fc39204fd751922f38367a647cb02eb0c421db9291061a180cc996cedba06992d3e4901f0a702c0b114012941920560eac094b4f20b73e54b0268726eebf8d2f9d79492006ef791b0a39c7f1db470002ec46938b15de0408a00dd8f1ff9e619c92ef4702d81f149f3c4449317ca5803bd7d1de9a39dd28731c0a4d828235e8664f9e814f56423df702cc44acc4d02d763e5c5fc714738a3e5818e191b55e9f82cee1fd2c0ac723d59fed51df90e496016deede01c0112ae715240104a72ba57fe487faa6480ae35264fbd84b6efef12c0120c1affddf40d619fa480a04e96e5b384cde2410200472002ea400c3f87ce915ada8179a05f1237a1bcdcf1e6060b340cd5568b56efc4a8509b9605d9ff4bebd6408a1974cb025344fcb49ecf0a55e2258032918425c6670d04ab1c0a629ae17ec6ddd370fa48131305717eb7be70134c902eb03c8fba4c8e92e2e38028b3deb0815d646cd0c0c05b9d9e5d5d9733818e0523c85431e9429e50847031fcb208f421ac598e1819ff00da3097cfcb4fc0a062bf2be26588eb38604d7dfe45730dbf9fcf4cb030a694d957ccc877207c679c1b36f15c6e40a9c9f096aaf72324a519605d904895c808e02cf40418d2d57a4e15f4f4fe4814d4a530dc3f62823b0c0cfd2c80b45c44e9a7e027b88f6f46722967bf020f36227bd324ecd0b8a07bff7232756311269040a10bd644e49cea651c648163c67f6c378e7edf6b1c0a32e1e5ff7a68db60860444aad4de73452cc8cc701f6611576d0297a925b9205453394e253e7db56cacb0313fb7aed8aa370094e3808088710b5dc418818b1c0cd2618379aa24056ae648085d8d6ebed9791f128c90195ddab8afceaa70fff9206b423f5e1f0fba9fc45240b562b60873538d2a7a7e681527f047181f674d84102005560032d44cebff7dfc6a826a181467db19829ce08ab86c90130f45cd7e04da001f816c601b2d184740b9028df88dd8c662610ee5ee781248f6b76e701b9ad635d3c08015f801197ffe07ffdc800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7545723772) (instOfNatNat (nat_lit 7545723772))) (@OfNat.ofNat Nat (nat_lit 7546983804) (instOfNatNat (nat_lit 7546983804))) (@OfNat.ofNat Nat (nat_lit 6613311553055988944766207547592411041005813659841035172297064151018467897024170837438461873234018261737570717616578759567140711450678765187611590348734649457258875799399691054392448999746043607908058899142923513731173375070676537087489655282845131062762649648418476225810216940202056207897859812619154327845969725507711628607313641355209044747910722368206228874158169353355901306186478180427174705035230788484423645591187274808849420974611050137323888492988745754316050222542323751400533424003851923924922524323805082753370357008988715555266773202250050720870530554720379490098904003868229456910632296880412471228739134703500612151500156235700348417664892478548968334318916839918748263169235844228509219855315581289013132416784840504851485686905393281322295939842493761143175802750415117032750334149338869745529687729362291751538174594849831697538777746452918523750034789095292718759367734940272001395382459828626408361768012274415484541258266063510342069800608760148780597230736757822422994447549249057376802057803158827661464712127129224672428800085426216106643878068846036071666842452917886432421460130562212286444985192395127554693020535378709682941094389997405703110200134409290477988320706261716518435648582919803614901619293429847123323677901462332814596438778955606132849768432466988794643679010898878829307536714827094585550924991654499143026806353435183025015837500913298620626551788706567404640602774688693032642008298287288689457818954894700057963908136277141913685489555587361149672026655533422425620392135126499202235409806855786267874970149780642556759211415936447141718642163372271168987354421278378920575413158535523686357669787572732948099401425521053643652568854467032997662848396413223134733415166524793920125968170977867969599667358109988932614858724482506783141020589603768841480025817844660083109204891500502872962879020102571273295003563318754633391021873174486401658230945499085212459669193923051725866302135276277153488787087714985504998458981864674094242409841174860087454044453242968099851959648515137613030628253761610466303114460524864671873337262555294331927559177415325294848181248591514192510728629173129939369130256274088695913894497568423993985776009370874157703364176352533382265773359162980395065856976542428106018149533238654797414174335629224516780384392906484787647280755086887473688183001005062209899029943790851658923498200365025741868260648205390127662882639231811734827977763184855109437203716753557365120537724899563206572561643021735664510905091136811930792296589307642817563538292368844558918615564289) (instOfNatNat (nat_lit 6613311553055988944766207547592411041005813659841035172297064151018467897024170837438461873234018261737570717616578759567140711450678765187611590348734649457258875799399691054392448999746043607908058899142923513731173375070676537087489655282845131062762649648418476225810216940202056207897859812619154327845969725507711628607313641355209044747910722368206228874158169353355901306186478180427174705035230788484423645591187274808849420974611050137323888492988745754316050222542323751400533424003851923924922524323805082753370357008988715555266773202250050720870530554720379490098904003868229456910632296880412471228739134703500612151500156235700348417664892478548968334318916839918748263169235844228509219855315581289013132416784840504851485686905393281322295939842493761143175802750415117032750334149338869745529687729362291751538174594849831697538777746452918523750034789095292718759367734940272001395382459828626408361768012274415484541258266063510342069800608760148780597230736757822422994447549249057376802057803158827661464712127129224672428800085426216106643878068846036071666842452917886432421460130562212286444985192395127554693020535378709682941094389997405703110200134409290477988320706261716518435648582919803614901619293429847123323677901462332814596438778955606132849768432466988794643679010898878829307536714827094585550924991654499143026806353435183025015837500913298620626551788706567404640602774688693032642008298287288689457818954894700057963908136277141913685489555587361149672026655533422425620392135126499202235409806855786267874970149780642556759211415936447141718642163372271168987354421278378920575413158535523686357669787572732948099401425521053643652568854467032997662848396413223134733415166524793920125968170977867969599667358109988932614858724482506783141020589603768841480025817844660083109204891500502872962879020102571273295003563318754633391021873174486401658230945499085212459669193923051725866302135276277153488787087714985504998458981864674094242409841174860087454044453242968099851959648515137613030628253761610466303114460524864671873337262555294331927559177415325294848181248591514192510728629173129939369130256274088695913894497568423993985776009370874157703364176352533382265773359162980395065856976542428106018149533238654797414174335629224516780384392906484787647280755086887473688183001005062209899029943790851658923498200365025741868260648205390127662882639231811734827977763184855109437203716753557365120537724899563206572561643021735664510905091136811930792296589307642817563538292368844558918615564289)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece208_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece208_q852_oai
