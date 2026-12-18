-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece775_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:52:16.760588+00:00
-- url     : https://prove2.me/submissions/97e7149d-f867-49e7-997e-1a58619aeb16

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
private theorem piece775_q852_oai : Chunk 53157600000 53208236588 :=
  certify 0x397229e7ff0a38e427a4900aa2cdf2d066c99806359b822e81c44f6fc0a1f53f3456d4a183962810002d00011f63a3a398174430cfcc900fda386bc93d119c2602580077f830e60b34d3f411c0cd8690698bd5804896281062923b5fac01f28d0c079792cdaca2e2f356081000410000ec7ede19e5c2d8ad433b2c031c5e904437a8696a58e0694e3c9e1803f21fad470069c040093124d907a04001040003ebec291db45b8adfe47cb0377d820b95884728b4a38063652f820d7289199c50082bfdd9b3ec1ca8482040010c000364be928706b8f2cf8a74b03cf8ec0e1ee09f501ce920178953158642453cd8324056f913457fea3ac22a2805d8f3ba888ddd2b0e6c901ff73a07eefebfb47e2381add3fa4cc46563fe44500317f08f6e9141ff7a00fa9204ee6940cf6a43033a4ad212d8a3dc968201a0bb3e165d9820964300c8f824eddcf04ac1f80011f4148c488618efc0e4b097f66afd3fb9e8197dbf4e2b0a65310e7c9020008200015bca78c3bdebabb4724a580e4998744da2e1ceecf1c08ce154d397a1c46de810004100008451923ccbe9c57e06ec900489597b6e47481f8cce58064d597683833d37ed51c0cfb7cd1d1b847dc6d88e01658cfeb1f7b6a48f405796fd2df1a774a7e8604305123958af018ebf0080236b950f10026df80203fe36f7896451f3652c009bc9df1f992043d1d24810003f00006604b2e2d79c83188714900f630d06d0a0b2001f800b758adb5706d287d4501c5fb4b7255618d8cd8a005d54d6d012b759a3040fc2a19d45e4b84a37e0093f987e46c8fff9bcecb020007e0000a078fcf7f09deb3f1f81bbb10b2e8ad83b0ec01c1e2776a05d8e937e04000f400008e7f147c30a11e850514068bbe98e3d9243101860119960f5e71cad633f01644abc24b3d73637a04000ec0000b9c2b78e6988b4ea6fecb0081e7dacc76821cbd4ba5805159a6a2cc41fd59e3f2c0e9424b42d6ce31cbb88e01c22b9ed8e3a13a2fe64b033f8023caee12d89d22380f1eb164feac866afe45017397f060e694ce63a8a060402605c7401a31bf1409fe7765b8c0bcb107e015c5fb998c92c93700e6a5f73f387f1336a181bf8456371ee6f34241033f8d5f4467949997a06d99c5a642042f2da394b02000720000055e4c7bbc3a97eed6c6580220dd82305f83b0fb0c08001b7ffffd2b02595abfd8224a080e1be4e8c85b86e8ec0a361fd8518bef965e68e00b6311fce9263824f94700c0c47c36f4f66381e180503b87f98b1e6deec0f624f2ab4ab0636d88600784c4732eeaef50f408001b7fffe8000c7fffe80005800038000f8000d (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 53157600000) (instOfNatNat (nat_lit 53157600000))) (@OfNat.ofNat Nat (nat_lit 53208236588) (instOfNatNat (nat_lit 53208236588))) (@OfNat.ofNat Nat (nat_lit 3865685130590929354526786535142848704656941476073181314838780804265802512359592193512257411732872239646326294987335951825478053733773540187087071383987186845626504824259582629195244611804752516979979824567314402569895555239324202542653714264230691273770411720187339600500582043279906350927794452679054541493681645856592020883649769478782764714866914558689893495815481179166929098015341474265195807147468510874652593485996100181766305155060756391876519154094174082489464262005754620257362737327598663760341002153461179389281575914504245344057090755476014254059041206657742204116994874963185635616835503396428096476260268032361572429774828783405739582023508461967269092003827252589644368235828050113558721996105426247478160570569666530096545438801989880063596979870511245559809610149176541350908207767253796532532233551662042803017708386474167694755929442678557119307506082689580759781054627816625309831047154937013009716029235062764523831582087466219770899738587233197273050779471727767980870153972153244121583134507632909398939790563699606964699703172803400834419165592220949954779264509112902505370019856532542902233243947388597679707361209928557677657532014623525177038451042216415640266860799327417204251167508938951818166307960090911708751644946911238895571193962596186078050294582995374346252641665434054532883523686140319591057309756937659092273112594937638940545522220523333893024337324847584699957281403090537142849596109611699673520648858739698717840996288038294180734661346573950559543743599068882002761047733671328707603120280641459262539535734585558194319540358314133408275178131300799342456604100856237187931099604984182999932539040169758558125881797533665022786863711140756972180459571120656412469661789237542281464570169216000640989226770690457391796699496054132597640042058290831191109775976634309606372863649289893755789950241506435962403390105862288574623124568308888252424538930926590506712111108670029601283753722502481788645590313540187568258340329895971325847550884577427482243431446350353110636963072655527909098150240867576632948863494125208004609942029016943004982328814329065982163632351744967757516257832025729017950504305425914803983369170683264323294585188121666347515652781652994433708412932102460010228769169072356244729481897177357564904376351909560674942989) (instOfNatNat (nat_lit 3865685130590929354526786535142848704656941476073181314838780804265802512359592193512257411732872239646326294987335951825478053733773540187087071383987186845626504824259582629195244611804752516979979824567314402569895555239324202542653714264230691273770411720187339600500582043279906350927794452679054541493681645856592020883649769478782764714866914558689893495815481179166929098015341474265195807147468510874652593485996100181766305155060756391876519154094174082489464262005754620257362737327598663760341002153461179389281575914504245344057090755476014254059041206657742204116994874963185635616835503396428096476260268032361572429774828783405739582023508461967269092003827252589644368235828050113558721996105426247478160570569666530096545438801989880063596979870511245559809610149176541350908207767253796532532233551662042803017708386474167694755929442678557119307506082689580759781054627816625309831047154937013009716029235062764523831582087466219770899738587233197273050779471727767980870153972153244121583134507632909398939790563699606964699703172803400834419165592220949954779264509112902505370019856532542902233243947388597679707361209928557677657532014623525177038451042216415640266860799327417204251167508938951818166307960090911708751644946911238895571193962596186078050294582995374346252641665434054532883523686140319591057309756937659092273112594937638940545522220523333893024337324847584699957281403090537142849596109611699673520648858739698717840996288038294180734661346573950559543743599068882002761047733671328707603120280641459262539535734585558194319540358314133408275178131300799342456604100856237187931099604984182999932539040169758558125881797533665022786863711140756972180459571120656412469661789237542281464570169216000640989226770690457391796699496054132597640042058290831191109775976634309606372863649289893755789950241506435962403390105862288574623124568308888252424538930926590506712111108670029601283753722502481788645590313540187568258340329895971325847550884577427482243431446350353110636963072655527909098150240867576632948863494125208004609942029016943004982328814329065982163632351744967757516257832025729017950504305425914803983369170683264323294585188121666347515652781652994433708412932102460010228769169072356244729481897177357564904376351909560674942989)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece775_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece775_q852_oai
