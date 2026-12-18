-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece713_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:49:54.494162+00:00
-- url     : https://prove2.me/submissions/01c9643f-7e54-474c-9438-7b938fb0c8c0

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
private theorem piece713_q852_oai : Chunk 42649118364 42695277952 :=
  certify 0x30003d0003622bb8f59c75148335172c03ea40ca0126cba460ee480d7457ed9ee68f935410015b6818c1f2d85d7a0602c9bf7c2bcc170f408003a800182e89b4212a7148eaece4808c1d4a81c81347e1d5c9008a2334be2d5a0f5aeb92030845ca0b4518a4a2ac70326b92235c083ba0df80438a020af0350c7ddc5031bc195f1737d2b6d5d920106a7101d74ad833bf0228f90c6d2e815ef7a00ae47dadc7019ff00c30284ccf969be244fdd81000710002c02d50caa82e3ecdc7b1c06ab119842e6030395029604001b40009831c9593daa8bb2a57c703c9b4a8c6b760fdbab8a038c943b53d2bf9f15c300d494a24d7166c17201bd664b7d6fc9da32c3019fd0d84fe9d826c5f809421dab3b629a072c1028056d63fa1ddd77200341655faa14271219c70079247819e6ec949d8100069000221858af3d64944f5e0c50327441e801e72eacdf805f94d5fc69772b589bc90089fed3b345e80e661134746d8108f41c134fb71edbf800328000eb31b25e96a2e21a9f86040018400060858e2b86c4a066b162cb008c98a700a01baabc8b920369681f0774204b3d0408250b87b742acad9e810005d00015e3fdbc2128f78f24f032c060b9c0c527762599e57960753166583c184f42dc3018181afc793c49a315ecef0c023594806d97e3fc0e081a95bee86796454aafc013d7e0ed4025023f7e01b0385b3e31f68269d2b34023aa35baf267c2ade81000570000e769ca1efe51c4f9c071c0362af86f00678d7ce081000530000a66e97507433fd20dc9b2c0e5cbcb5b624fde0fcf8e0366ddbd53c1881fbf8c700108fccd978e44d72019aa36ac24db35921430181802c019a989b1ba4d007c90356907ed53f05bf0df806e6625a992c2b1be209274c03095cbbaa540587d0004d000045024ce188c6c0cc7b9c9007bdd068a18cafe35f806616f6c58465233e50c02ba5f73334aa338e7e005871c450b3236d6ee1b340e9ec797fcb3a7726f860400124000035f05dbf9c248b7bb002c811eeaffd971d4999205d08620cefb8a6819d47030fd054964a69f663820400113fffe83e19c6b333f93c154303a92084b695b2ef39e8a066708b60c10baf423f00e27b22b30a9e18a5305e698071c795d0dc4b82bbcfe0007dfffec10858ed432599c26c592006090ddb2adc45b567c7002642f0eb6a999a76b8920005a51fcf479afea031408001d8001180011800018000a800088000c8000a (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 42649118364) (instOfNatNat (nat_lit 42649118364))) (@OfNat.ofNat Nat (nat_lit 42695277952) (instOfNatNat (nat_lit 42695277952))) (@OfNat.ofNat Nat (nat_lit 56091759582951951696402874251209569978263603829729768295398733482416303293205861233380454334512995775865529931206290350087579912889284236878596555918136495481240645510285243326765226646980674510948445670410340676948016172225300004062958752539880166727619956998975429393197307954992455395910719060592961786455319802071631714995246594312761971189438733422922496473274461119248682268907057465009577262915360895071891354120908223548018062959867324010385696394954390735489137440851771112372613539875526682540982195394520343026386938271526711251947854566342617510949421428742826906368187263728283334897039191200956180213002694383576523485645566238299350661177363287600904227819255675306302020463523908507287990777602967974310268546109589207773032088738350301429002849067928156901640734860928548557287177830692635308211995528731160744069203416553576828533225482826965317659369435655388291600799949735702749072472229749990737131810504641766515239264916282391535157091788170723448532025306487590001038844350175777145445265990152708875395220466451926280680350356350479893175955710648422636259676752898941554277531885061618397852222284788282037117242982410273168139362492920599961682805827650755808221316765644609957408279476520196586254790569335776926254390196348500553486687941445797277066204753487760767361285318638686448598564972902564580801655098266451028062890751114827629154537010651304159616612835366529906100042507584790860086007480865632101117947274851508035707433314888414573499317513525978185260886588637877838744857506580611837271878169815241761825965497564989142544193551531340719195738999696482250119531380811728990987339939893434449418662354546845604115730403638249532553549474959916259770505921216840566663782146373373422087188737325526182925624612298514402262116699036306001890898963155985623814345957163340968589861614937015292984139767836657414056566147731834207404602329452601787437434226974582968447510884025109218331323935524877980782645254834180068223561863770515676405362957129192961072506102998396779497106311091860902047091834955491909746903213373006662251822396140747685990964799797644635469870817616165601290) (instOfNatNat (nat_lit 56091759582951951696402874251209569978263603829729768295398733482416303293205861233380454334512995775865529931206290350087579912889284236878596555918136495481240645510285243326765226646980674510948445670410340676948016172225300004062958752539880166727619956998975429393197307954992455395910719060592961786455319802071631714995246594312761971189438733422922496473274461119248682268907057465009577262915360895071891354120908223548018062959867324010385696394954390735489137440851771112372613539875526682540982195394520343026386938271526711251947854566342617510949421428742826906368187263728283334897039191200956180213002694383576523485645566238299350661177363287600904227819255675306302020463523908507287990777602967974310268546109589207773032088738350301429002849067928156901640734860928548557287177830692635308211995528731160744069203416553576828533225482826965317659369435655388291600799949735702749072472229749990737131810504641766515239264916282391535157091788170723448532025306487590001038844350175777145445265990152708875395220466451926280680350356350479893175955710648422636259676752898941554277531885061618397852222284788282037117242982410273168139362492920599961682805827650755808221316765644609957408279476520196586254790569335776926254390196348500553486687941445797277066204753487760767361285318638686448598564972902564580801655098266451028062890751114827629154537010651304159616612835366529906100042507584790860086007480865632101117947274851508035707433314888414573499317513525978185260886588637877838744857506580611837271878169815241761825965497564989142544193551531340719195738999696482250119531380811728990987339939893434449418662354546845604115730403638249532553549474959916259770505921216840566663782146373373422087188737325526182925624612298514402262116699036306001890898963155985623814345957163340968589861614937015292984139767836657414056566147731834207404602329452601787437434226974582968447510884025109218331323935524877980782645254834180068223561863770515676405362957129192961072506102998396779497106311091860902047091834955491909746903213373006662251822396140747685990964799797644635469870817616165601290)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece713_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece713_q852_oai
