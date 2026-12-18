-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece539_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:44:01.681202+00:00
-- url     : https://prove2.me/submissions/25051a0a-7533-4892-8f0d-87efaa1c71ba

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
private theorem piece539_q852_oai : Chunk 23309256092 23316450412 :=
  certify 0x5c1d4368d48c587458201cf68862934a421270402458b9fd7755499f36446ea800b880de5a22d8cb8f03f58a2cc2d06906713e58006095bad68b532127306486612d16081d129425c869ad0f411d67f9ed89f0cbd96065af5866439f05a85c302562974f63855a01e4f2be1d27951d58df7340958a5d3d8e156666a685e86949a0756c100d4d0bd0d29340ead8201e00aeff24c4ebe9758dc8fdb03311c4e80d8c2597a0f577ef7ad0beb0d29c900b05aa476b92761b09d48baefc832c404899698dd05300015000070008300000069d3395ea6e2c4b4a32c07d4426f9ada042580aa4815376956a0c1f9ea27212c0d51033ef1cb61357fd49601a673dde3d1c89dc1c302afc3c464fd89b4f3f492008ae28bfe5aadc15d040699be2716ce7be1671648063208ed1f2804df674c90354e57d8c425339ba7a3806ea2546a8eb5b49cd71c00ccc98ad231a8fec66280772775e2e8e222833b1c0c42b39fa7608c1e388604a1305fe3c24945b943025be8c7b96f6bb47201d74f10375f595a230407b565810c41e2ad2a0801181c7da23396c25c101036de4bb056551ab82074bc5c32d0875326d04019af42920938c749e8142543be75a42c6693cc900f3eeca4232d7edb4820161d6929f62827e499c4b031aa493e811533be4056580977523fda2c3eadc0389d4d316adeb8b3d959606830e6cc1de4d82e403b760686356ffb676074688fa32d76166964300ff5285331a4a7745eca5815f28ec8cf66dccb8fafca7487fced3dac7c8a00143058471774a2e40d04f4e1b2578a2105a2811cccb11922f0f04efc04936fc6697788f689001acae0515d43b56f44932f3cb1a7e8be3df1f67a00c2cb7d5db6cc2ba70401a5412931e92b55f338e014087de2e0a75e9f505b5dd6401e8c4732f5a8565fbf930efbfa55f7eb5f724032c12757ee97301f9ce046a81e61943a5f9a5ccbb9cbe37449edd11a8758e06f62b9aa089e0236f403c3bf684b5e83a0fb08aaa606fe3142fdbc4cb2e0e657eae9c371cc8408a01fe1024b89365aeafb942e764096fb1ebe2f110edc7e405e5bcb833d21abd01f663b743c80d76b1a450bfb66e9a921bde4d0059f516d84233116fe1805c46772b683676b9005238249541f1da58f603a201ff9fbcdf2ce4c3626850904c58fc51098602347aab9b20c1a6038ed935700ea5fe7c7d90f0571e9b698cab258218b1840c4f006156cb7968e5fcf23941e981cba6ae1c68af2b63cfc8883f2c938d0425d42c6e98143bb85c680842cb7007f543c9cfc00c2e0803c3b50297abab1bc199ac15c0e19d678aa354336dd8e23a35f5ecc80dde8c7006511261dbd35b0007effffd00078ffff7848a485fb6c0c8172c5013e4ec860a86885d0cbe5812469563e1624051ce5f2c080b14bac968ba607fbe4815bc34813a681f91e0c503aa63e7554231541ef3920746d665414dbe1ca61c70155c5a354a42e15c48e38063b011f538d3be0d70c0275817e726d1667e7b8e07a47ef1485e6362270406f8190c1a3322fa618604f502c2fb0b0f1473040a7edbd18b936bf53786007908fedcd3371e2cc3038ee565541d942c77a01be91f77282c36d8bf0275726335a92577b782017d7197537f6a88bbf03e41c528fb83d1db818091028fa9d5c43b4c5006b98bae95a8a38edf8090124d8a6904ba346cc9022adf6363b97cd6a056b67a636abec22bc872402fc1ab88314af1f760703ce65ac6c40cbef40104424fb4717e87a9e281a3b26d278a9d83b90097660083bdd5547b8638030eb4c639fd992b8f7c5575c7102148dec78a063852b9e8f92204670402defcd76fddfb32d728e014be31e9802862d3a8003a80008800057ffff80006800048000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23309256092) (instOfNatNat (nat_lit 23309256092))) (@OfNat.ofNat Nat (nat_lit 23316450412) (instOfNatNat (nat_lit 23316450412))) (@OfNat.ofNat Nat (nat_lit 2474689253792359946939817072963247158874310637163083210640980011178280957038618421752974611930002435609348540314113367626829234034418377412434805594324136414009525401516939803353042446148712447340246836208725251172166856484390764339854927997983194834861729163364503839806722602068770736292703064411940554847862807120746869014228221399986757614023332204529652786296666405594255434886575117299274172456988925639862418834780857223071315040494821835624608421198355176784308220972036855377804795217914228430772184093055031960861081762631314547046447698218331414465267535140842999962015932510916311939504478482046014379452864033769439156552042062962030994993422677372362428695756058326103128265557451376629233300593068276372529377698480191655873922382893829460074501159287072214750695970867873859931047707298660578829629203958649276548510657134370471286063726900238131089265684293086825905839882224033138771635447892454520445991468173462548221260759707605695594378662939995710674437818148858705025175257785749019223811381815254002116878429307580068743887445457617403396077403686500241239461058508108990656878103409462117590433554350240007817385512057865661670700984680435901639201069201461079721328685085922173665428981472057458512046148445943614945685231005849531893167431579102810295516300733106205473053680896670258208148818098233574693163301762974505069448465883492951103386062189079936666553417368666821256384444803094157143624853767345267157822084788205824466171472494961184525691081331448439175813026600207420932435657145888954795813412215981468650491318290943110751282467159013668136428160268875059553588916885616824588648980499172464351499181511465182033854344756677959826211229509028752823955425163397457426479654053858546005932737354929710928479624885583429738597712033182036237926625308429008708240142576620321172401066941387483441033038878097521821017809336433258909378271263056290549956092444044379101340739712784330647110478246114098506542726947725588311304463678052698692292516245441125598191389108645981999277052326519868248575808917509840859895526342684673362165684610939584020252036464419676665827607968774073268149103401193332184875205188297692603514959543006098008448990222139047125412750717651609812037343657752043524778644476645183785542485054591228518136756935703168062957213074442230847045297059826374146294283638473012087238000749828711160246419982623259356354712071929503411597893031415383356429475308373836720822548916748973801593721974678752783313293940106267137546958550155267365964507573185725029197696398688413049065928591776137577741503504920609785727512356411066791286922836329199024730736422530240971136691693592692835754260177197630005396628526035613100341406387443312469466701714148302324189996928897289852122161750057596143167942986974410310699349339149589007508158012919896206425346818223898523495103372351435953153130303811734285063085852338373797441148268252031095015393008696884946308352970650575180808751297591572672791701562510272035442030107458501420346574978155314024933135605605412841744361676834299843650597438324066202320446231047486440280361142878909429981774365161016711653759794218755142702892691128856495294145041219428016040145807186438074289675996367314542845723462141535059973) (instOfNatNat (nat_lit 2474689253792359946939817072963247158874310637163083210640980011178280957038618421752974611930002435609348540314113367626829234034418377412434805594324136414009525401516939803353042446148712447340246836208725251172166856484390764339854927997983194834861729163364503839806722602068770736292703064411940554847862807120746869014228221399986757614023332204529652786296666405594255434886575117299274172456988925639862418834780857223071315040494821835624608421198355176784308220972036855377804795217914228430772184093055031960861081762631314547046447698218331414465267535140842999962015932510916311939504478482046014379452864033769439156552042062962030994993422677372362428695756058326103128265557451376629233300593068276372529377698480191655873922382893829460074501159287072214750695970867873859931047707298660578829629203958649276548510657134370471286063726900238131089265684293086825905839882224033138771635447892454520445991468173462548221260759707605695594378662939995710674437818148858705025175257785749019223811381815254002116878429307580068743887445457617403396077403686500241239461058508108990656878103409462117590433554350240007817385512057865661670700984680435901639201069201461079721328685085922173665428981472057458512046148445943614945685231005849531893167431579102810295516300733106205473053680896670258208148818098233574693163301762974505069448465883492951103386062189079936666553417368666821256384444803094157143624853767345267157822084788205824466171472494961184525691081331448439175813026600207420932435657145888954795813412215981468650491318290943110751282467159013668136428160268875059553588916885616824588648980499172464351499181511465182033854344756677959826211229509028752823955425163397457426479654053858546005932737354929710928479624885583429738597712033182036237926625308429008708240142576620321172401066941387483441033038878097521821017809336433258909378271263056290549956092444044379101340739712784330647110478246114098506542726947725588311304463678052698692292516245441125598191389108645981999277052326519868248575808917509840859895526342684673362165684610939584020252036464419676665827607968774073268149103401193332184875205188297692603514959543006098008448990222139047125412750717651609812037343657752043524778644476645183785542485054591228518136756935703168062957213074442230847045297059826374146294283638473012087238000749828711160246419982623259356354712071929503411597893031415383356429475308373836720822548916748973801593721974678752783313293940106267137546958550155267365964507573185725029197696398688413049065928591776137577741503504920609785727512356411066791286922836329199024730736422530240971136691693592692835754260177197630005396628526035613100341406387443312469466701714148302324189996928897289852122161750057596143167942986974410310699349339149589007508158012919896206425346818223898523495103372351435953153130303811734285063085852338373797441148268252031095015393008696884946308352970650575180808751297591572672791701562510272035442030107458501420346574978155314024933135605605412841744361676834299843650597438324066202320446231047486440280361142878909429981774365161016711653759794218755142702892691128856495294145041219428016040145807186438074289675996367314542845723462141535059973)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece539_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece539_q852_oai
