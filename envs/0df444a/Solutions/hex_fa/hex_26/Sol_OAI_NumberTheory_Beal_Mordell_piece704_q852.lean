-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece704_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:49:42.622701+00:00
-- url     : https://prove2.me/submissions/f08a500e-196e-4f06-b3ed-406b5a8b132a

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
private theorem piece704_q852_oai : Chunk 42056059176 42098982032 :=
  certify 0x1cd3c688328081015e6e481000550001d4265c3ec04a3a6bce532c0ce58a6313c279c46e2f9607507aebf4f655c1f904009084837102a193766280b71bdaf6302e095bd00ee4b34832389761282040016c000600285bf03e4521dc62c7030262f6d57d8730f446380978295daf83fae86bcc900f07bc77f443d33186192011eecb6e259c745e9c3039b6f569edc9f05557638020a3ef8f0ce9c2eec060f30792548d3a1d426480bade92671a68ee20fc08002d8000b2f3a1043ee59cf6b14b9606697cfb28d65a8aa74b2408002c8000ac2d1067e9e5404594abe6807b2efb1d28a1e8a7a1f2c0ec6422b6ffd3f38ac18e07277cc8ef9cdf99b5547011d469b50a795ca4de1803529647d59c060909c50323cefa684b151c93820310701e7ae381416f406a3ee7331aa94da810005700011d71f5bebf9bbaa77d672c0062f1baaa8bc9882ab8e0710f980af1870aafa5140c4681c1700480c7f386001e4e3b2c63d9144c792408002a80007e36a73b069a00214b62801d3f00134906cbb11c4cd014180a0be8002980006e61a9a6b7e16ade0222805a239c3a63a12ec57bc900fbf36850351886ae618036ee47fc7aadd4234f80655c03726c5be61f2b16dec00144000213ad86c7ad483f4c499240026849c16c760d8ec7e4815eab6e68dc7aaf956fc9026e0576cbb0c17b295b9207c54eba710a8e4a7891401b475637d7059926a0803e869962bbff3b50318a95f30b0946fd6bb65807de88476cda9dd52fc0a1738f168cca6ca16de481ebd04c50e1e731b90313cdd28fc29cadb804d9c760f08ad782b3b285f5c02b83e6d217f5a76dfc0013c0001c9d9ec4ddc8fe5f9bf006e30269e196a1bc018a0400134000164be47c1d3012f27395b340280089077cffba8731d9603f6271c6dc0ec3d24c47033342a6aad2e269ea063804ac190c0dbca18f970c03c7b8e341d4c5a5760131324221767a1e770402f8f882c0b7220a976a480f4e810263922c62ec037f8dc842b4717d85e2804b240f2b021d7edc08002480000ed96dc5554fd31786264807b7ab5d8e53c0c200bc9037830b1a09283a41908a0113c2b81a155ec3cf400fac191573d268e72e2801075aef072edebf043a15d500642d421d6c4f169fc0011bffff8f6f9ec666f10593064cb00daead502c6431f628204487b0c91807639b97140800227fffd05a6c8ddfd2d499270d96004c1c27e960888b151140800208001a8000d7fffe80006800048000c8000a (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 42056059176) (instOfNatNat (nat_lit 42056059176))) (@OfNat.ofNat Nat (nat_lit 42098982032) (instOfNatNat (nat_lit 42098982032))) (@OfNat.ofNat Nat (nat_lit 174908979287459949057521644032041016156108085059944431183473499411194482264627491482480564884935684126408578523263673592465053786162206417233015974171375350228046226168107876538920467586418085151496739483970494949176744798917790242556373815064858093977531180614183128076618351688241249727617132872494657377586011346809829880172302806310079145114236299279117339969918301796850351490383396102071672973638381400308873761396016567880308839629903274487659524674108050333976482639135448874818191974403840515644890081911641305640013433321788827766460508682579641996943464403775491715482212625620866891990147068591379590301109942817197950805234208446983900959421183349703609301325870183800140029253113416755938065914690618925112483770642912234193860445056095262737646589346065027752168323180165725026732724167517480901727230335537541385198217995977469104007943834035471367182917909744454977124895471384896699869343675240812553375157524085169662532838196176540884075586743238381491164055264993238399689559760646332328718123658354180296059569186711520228155407867166335913463525722869244446913847958627043176979847888476076026754189486199508981908963055496391881436358966594084964791156624478983935112826607679338929011158750766597697828275036835751161624289774301797849339192562191313019297054239734586735586961955106742514001909825130651441650160378841130879064154049428681009061218849080807596062171159410778104564345211179896379835506545752669876547184134503164440607102443976415436957986707259981596252974340176747396568945143958480007292316457242887875676164363507265078223524669611807317595037795076078796757549443119328393625686565112986890058597975856238655467277891512559700983716295520405509753452957502891174150848234111681818345834549982227255598201279511914983922006435495519106322266385150503599328429259582261565926676738543881780377032760594753295048835769058454708650276644994688923117750959334521299021295589182049120711200846388893592342900247552392561996801839441703336448445880052240216497179977377088782431791326968715099612477123744714033861225798171406112594284449242817778079866943750689519101471775616497781445539448216191353401592397919944714) (instOfNatNat (nat_lit 174908979287459949057521644032041016156108085059944431183473499411194482264627491482480564884935684126408578523263673592465053786162206417233015974171375350228046226168107876538920467586418085151496739483970494949176744798917790242556373815064858093977531180614183128076618351688241249727617132872494657377586011346809829880172302806310079145114236299279117339969918301796850351490383396102071672973638381400308873761396016567880308839629903274487659524674108050333976482639135448874818191974403840515644890081911641305640013433321788827766460508682579641996943464403775491715482212625620866891990147068591379590301109942817197950805234208446983900959421183349703609301325870183800140029253113416755938065914690618925112483770642912234193860445056095262737646589346065027752168323180165725026732724167517480901727230335537541385198217995977469104007943834035471367182917909744454977124895471384896699869343675240812553375157524085169662532838196176540884075586743238381491164055264993238399689559760646332328718123658354180296059569186711520228155407867166335913463525722869244446913847958627043176979847888476076026754189486199508981908963055496391881436358966594084964791156624478983935112826607679338929011158750766597697828275036835751161624289774301797849339192562191313019297054239734586735586961955106742514001909825130651441650160378841130879064154049428681009061218849080807596062171159410778104564345211179896379835506545752669876547184134503164440607102443976415436957986707259981596252974340176747396568945143958480007292316457242887875676164363507265078223524669611807317595037795076078796757549443119328393625686565112986890058597975856238655467277891512559700983716295520405509753452957502891174150848234111681818345834549982227255598201279511914983922006435495519106322266385150503599328429259582261565926676738543881780377032760594753295048835769058454708650276644994688923117750959334521299021295589182049120711200846388893592342900247552392561996801839441703336448445880052240216497179977377088782431791326968715099612477123744714033861225798171406112594284449242817778079866943750689519101471775616497781445539448216191353401592397919944714)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece704_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece704_q852_oai
