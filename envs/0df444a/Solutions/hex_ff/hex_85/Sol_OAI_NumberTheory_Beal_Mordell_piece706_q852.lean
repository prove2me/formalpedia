-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece706_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:49:45.08148+00:00
-- url     : https://prove2.me/submissions/0f5b836d-e479-4552-8cf2-f24cd5418530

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
private theorem piece706_q852_oai : Chunk 42196037844 42238965352 :=
  certify 0x300025000187e4be1fc32deee3dea4901a04dff40f8c79ae26238087867e2cf0408a83b11c0223c4edd5324f5ee208e01692fb07a68208fa3f00b7a9cc197a0f1df121804a03ce5e77d57d12fc0506040017400059449b120ea07cca1d044b00c6859f63c5ac879ba8a079e32c645b86d1c950400163f6e40cd7d8cd7e04093aa01ae965f3f771408002d80009c69188f7d89dcd4c592481bdede4498fb5cbeec08002b800076de4649fce5d6bdaf364813c08d65209a241330bc9008810ad90b199cd0b8200fe2cbf144bfd52894bb34001c3c74aafb9378408183eae03e7d99d29231aef2000aa0001bbf3f4aabea658cce08a014ed93545680ac3051c7001e7de134d50e7cadd2380b3ba886fc938156e4103c9b59aabd5af4f87a072833cc422c104d87040374313b625cf40a868d9600cc8ecf77245acb8e11402fef623b725aa15fa89d1a60167f6272c2ac1853af863b68fb059a5e301f725800b3225ade59860d5fd2e51037f096a178d9c61d40014400020a76598a8a93abcd70408002780002a005de678e3b4f9b7559605ea1b2f73efb754238470094cb9410640342fe2c92063c2e298d820815840c7002bda5b5deb41595582064842f2cfafae33012bb9422f46ba9bc1f802d1309dc845a1723d039bb3e44922c77c5b61805441cb46f2601c118675ad50007770ebe006745b7b0004b000038572255ecfde143930c021e4b9ae1fad7b78f78e01d4236dc60853675a9c7015913b8de6c0bf375f8100046ffffecaae5245ebf51bfe50c05ad7136476bc25bbdec960400113ffff1427bb363d25fb4fa792407cd121fe7c6ca2404c8e06a149a29345724a8f40c1cb65b62ae6aafb4b8e05f29645bd057e8d40800207fffc29d62f38662fe9a92422681805a3e186c72a3065be4d0034f4122ce7bd4fcace380eb83a526b88117717c4901d7050120b2bd4929d792025253590d1a0eb367c3011ae6a7fc650b7bc7a0551f08d53b1ec97315fcb02f5bd9cee2f9fc7edf80271901280fdd0ca163ed5259014d7a1b7881748f71fab4881203d6c60046a470012c58f7cdd0882f90b920000a1ae301ee632ea0007dfffe8f3f845e8dbf724f856381630dbd24c34e19ce10c08001d7fff90ba3cbaf3c421b199a8e036399987ef319a255e72403fad22dad5266c35c48e01d5c013538677a58784700d36e93e7dfeeb5796181c4042631176b1f3b4101d07e27f065780379223806b8d06b90aeb8f0ec08001c7fff78000b7fffc80007800058000c8000a (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 42196037844) (instOfNatNat (nat_lit 42196037844))) (@OfNat.ofNat Nat (nat_lit 42238965352) (instOfNatNat (nat_lit 42238965352))) (@OfNat.ofNat Nat (nat_lit 387128143264614481126110995919391830545068606221058745184650926878784977330904637633444833827425681435614410129941053062575366107050703157679345438264023636865029108313224639178472122552942771006960484873585703174703458120246203730145897316631334725133833970684126830981961482329225638274688831659229076928039890951073959977046249313378723248852193131852129462082734467855519406138506038962795324445510040584818298906371191345907420095998701624316853596064795986814770790888448128508500882089470555395905320834419038332368544595226721466204265783470383889969386087716139364439689763889404561782024019341510110605104680879443585618542531773812521871438694093630192038445074925664361247019476022269257828955025691702726299052064652139071013815438503515446533894512411145707323103882111228706282814984044517118272443870341479518966091524685444959956690012982498424667499254247700034607567267740435777025761532072314965613857034748198169200325411483281254063262813330137123080924622254439429744270976079915340798308942038583040207450731180506229359039564316247081695349850134353730292763543293452808479670115828874289658353829575751184727898721375147874091275009847018665233139093122681135045717489623592247913908435925973128600586520569479732380610098980929731522342112236551323762643768718649940070921373467582978094667706796375306914472404447440862864589972865280961967734498707844217708233821357422059447271087054444840429139938202746148706762190836606051506112521280287556183982331222969359405848613528404653234685370835243261429315274916521719829805975503237258094660520460426934615681770259418653962632928197204149465105069944982426346854142863561624747189056983798993098213821398378446763895401033000904494959577967329192256324692341375327255668817171183893987206200321931286327248079867621960405686853475094088453058332615051157439370637902040844054065891192772402638055413214265649758790551178872349771104814257288755532901324288399533723297026057686963762974770320837967463159042958634448812032472990154859955835353994116011814491781509337855534637177049543976654120721402798350894959805512373132423489616797722165951591057760729252575804021321593010337676906625981612194310984254219616266) (instOfNatNat (nat_lit 387128143264614481126110995919391830545068606221058745184650926878784977330904637633444833827425681435614410129941053062575366107050703157679345438264023636865029108313224639178472122552942771006960484873585703174703458120246203730145897316631334725133833970684126830981961482329225638274688831659229076928039890951073959977046249313378723248852193131852129462082734467855519406138506038962795324445510040584818298906371191345907420095998701624316853596064795986814770790888448128508500882089470555395905320834419038332368544595226721466204265783470383889969386087716139364439689763889404561782024019341510110605104680879443585618542531773812521871438694093630192038445074925664361247019476022269257828955025691702726299052064652139071013815438503515446533894512411145707323103882111228706282814984044517118272443870341479518966091524685444959956690012982498424667499254247700034607567267740435777025761532072314965613857034748198169200325411483281254063262813330137123080924622254439429744270976079915340798308942038583040207450731180506229359039564316247081695349850134353730292763543293452808479670115828874289658353829575751184727898721375147874091275009847018665233139093122681135045717489623592247913908435925973128600586520569479732380610098980929731522342112236551323762643768718649940070921373467582978094667706796375306914472404447440862864589972865280961967734498707844217708233821357422059447271087054444840429139938202746148706762190836606051506112521280287556183982331222969359405848613528404653234685370835243261429315274916521719829805975503237258094660520460426934615681770259418653962632928197204149465105069944982426346854142863561624747189056983798993098213821398378446763895401033000904494959577967329192256324692341375327255668817171183893987206200321931286327248079867621960405686853475094088453058332615051157439370637902040844054065891192772402638055413214265649758790551178872349771104814257288755532901324288399533723297026057686963762974770320837967463159042958634448812032472990154859955835353994116011814491781509337855534637177049543976654120721402798350894959805512373132423489616797722165951591057760729252575804021321593010337676906625981612194310984254219616266)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece706_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece706_q852_oai
