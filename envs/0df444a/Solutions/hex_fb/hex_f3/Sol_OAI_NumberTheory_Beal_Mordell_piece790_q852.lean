-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece790_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:53:05.415756+00:00
-- url     : https://prove2.me/submissions/059900e4-7554-4d85-b252-95cab215f0b1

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
private theorem piece790_q852_oai : Chunk 54365660804 54420289648 :=
  certify 0x87d95da396c8584e4ca4b00f8a8a11bc8751d307069a074f0fbfba21727622e34b014180106d3c867906fa4f5d1c017e7f0677c4b66971864804b29b261db95fc2f90c00eddea2a446f915efaa9604001ac0014815de9dfd49ab6c746c700b65cbb508236ed9fed9204001cc001306cb1dc4f5c80888a31240251cd8a9ee1cc99aa3c960053a36e5d6eaf8f107524033e6ddc749c000b9703960198f7f5f21e5623785b2405060086066d1bd7d27c96c4702000e60009311dfa6beb80d70b8c979a06721a8a9963fe027b6f4b034b975093628218902a9200f97babee51305e91b32402d9b36c47acd3afdb5e4807199df672300a4dbd01053a4bbaa2cb659e763810007300043009a977ce838dfd06fc900e9b54942dd30440f08a00b0bab8a15782c58ed140e0c01a005eb806f588604001c4000f8cf7304e42c9a080df94b029f3f5d8124f5ea2aee38060a80a392c0318f2ac5009f55d385669e49bab8a04001b4000e22b56b9879d93d0a29140388c64f0fc7a5a2239a4800d670fd031ef3b0a70c011975b753eae66af45e48002e6ddc2f297dccded4900b1498add25af6a4db638005f95e2979a5e35f691c03a2fee41b6e12c6b2a8e025e40c32adb47bdbfb140b0c0b72b9382f6987e0012ed036e98d020e9430297d897cbee95d5f1820127ec1b4edbad6423f00d888809d459f1a51f800dae3247581b38f34102000d60006bb11988f517b9d855a181000670002ebf8d8748aff1a9bd9812c0091c104f7283356f9c8e006cf1262d64ba7bb34c700db8ce7d15882cda3e2380daa72f56f9e03fb3d00e4921f9b572dd448218097e03ff3b645062b6aacd00f4bc3c2de873f101f8067c7d35aa1ef4d0bd02000c200050d6bb2c0b7ceab6b1d119a066e2e15a05617bf12d12401947ebdc73287be4d48e01b34d9d6011ec8ca78b240619001d2b413eec376281f5239aed0bd45332c10317d6f4154691fa19f804cf21ca69eadffc3d02000ba00048f4725f6f94ebc7a402a581f5eb3d7fc1de3d808c50008d9450e46dd80808203edc30cfcef7f14e402d0d7c3c2337b4a983da681000590001e317b43730d9f65426b1c0dba0a590cd3f0217186010a2fcecfbb271fbb00671db881d2270b7b98a00dbbee5b977c69e3b02000a6000346d96e01ff84f3be4023806ff56a8815241d676364d03706ff76becac09d06b9206be5ed46d63bc0095040ef074f3e6e8b9cc2022806ff19be1f9dd4701951c07195270e48ee0091798e01beaff969aa31059291403fe39ad0a339be80fa280267bb3240e0342a3b0c03f17b50299095b29e8042b594ff009da375ff72c0168f829f82370fd1e810004f00014a98a26e7fde709b36572c0800248001f80018800098000d8000b8000f8000d (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 54365660804) (instOfNatNat (nat_lit 54365660804))) (@OfNat.ofNat Nat (nat_lit 54420289648) (instOfNatNat (nat_lit 54420289648))) (@OfNat.ofNat Nat (nat_lit 5763178642487136849478477097424961675409392971521210172205194066532598713703784703176962037712522022214161090966034752631023529948123618385110823208266214124063903830237513367198811594087316067231684385758163092831981060974984853583359708909364841124685103631125077171855077606003477794466565319367640810834017808301941282126247910849826123465218452795014288534797400516409618756507339748801917353247118835356032556374228170580152065432009548639475014247928089686158844100037990603823827714290564411999344818350530935114263646080350464985683731005498518856711287062709723707224957835137315404720786024824258035141316277273281785794798681294497390765746953295766825115213769068340379738920970097177081751393208357731578561308576353594196518107818876147061679367971003033799971506233015700635975552017002945109350404919154966106392040880182065090539135591871903085571458856518680528408140289234002429666974820507144929068246692309560060341322791649386885507805819265815668930627405766502139054447762307150134884073967119712717667984364257163502142461463347504499827325921346340080472767390120396247163614505933598146114999415104569102119794629022046856768945137121204173849126921468642921995215482721121405911202823714474942460865402607354181690615210521718228877621851292982295341619130931950977275529233509421484137582717432280968482378587322148743622090131968949017750524852470742694151423138209578481147291406667853063123560359666862134625078032077511198375711761287210046449249504502475149486659176738148071089391790760956909387723224741485848738535102861491903695585528285954098113611768229458157134146111617020213945164131321056190979096054587912530512558593891773230702770818309223977473033245724929172309288525356709959447016926996582805161977662797148466071934973890343061107275146102801601033326959311091275240409616914054753789116469552851370618793876494755241706631363975023011037230119556770004194515294526455827959706993626319249655139419476520530005807364992517883753272165555139848023992094525306543861014569365759854010845554901340130990770257931472074520621543424032508751964270463294431969664642674435320925193363128265284466613492883137059177700049655479376101104477352635373792215515904124863108605584878796372762943472132377114139042385624176021345586902173116979292102016396159411986496813251338017887805831333588270605630311471050332654732651638089687373006193732629560311143059685389) (instOfNatNat (nat_lit 5763178642487136849478477097424961675409392971521210172205194066532598713703784703176962037712522022214161090966034752631023529948123618385110823208266214124063903830237513367198811594087316067231684385758163092831981060974984853583359708909364841124685103631125077171855077606003477794466565319367640810834017808301941282126247910849826123465218452795014288534797400516409618756507339748801917353247118835356032556374228170580152065432009548639475014247928089686158844100037990603823827714290564411999344818350530935114263646080350464985683731005498518856711287062709723707224957835137315404720786024824258035141316277273281785794798681294497390765746953295766825115213769068340379738920970097177081751393208357731578561308576353594196518107818876147061679367971003033799971506233015700635975552017002945109350404919154966106392040880182065090539135591871903085571458856518680528408140289234002429666974820507144929068246692309560060341322791649386885507805819265815668930627405766502139054447762307150134884073967119712717667984364257163502142461463347504499827325921346340080472767390120396247163614505933598146114999415104569102119794629022046856768945137121204173849126921468642921995215482721121405911202823714474942460865402607354181690615210521718228877621851292982295341619130931950977275529233509421484137582717432280968482378587322148743622090131968949017750524852470742694151423138209578481147291406667853063123560359666862134625078032077511198375711761287210046449249504502475149486659176738148071089391790760956909387723224741485848738535102861491903695585528285954098113611768229458157134146111617020213945164131321056190979096054587912530512558593891773230702770818309223977473033245724929172309288525356709959447016926996582805161977662797148466071934973890343061107275146102801601033326959311091275240409616914054753789116469552851370618793876494755241706631363975023011037230119556770004194515294526455827959706993626319249655139419476520530005807364992517883753272165555139848023992094525306543861014569365759854010845554901340130990770257931472074520621543424032508751964270463294431969664642674435320925193363128265284466613492883137059177700049655479376101104477352635373792215515904124863108605584878796372762943472132377114139042385624176021345586902173116979292102016396159411986496813251338017887805831333588270605630311471050332654732651638089687373006193732629560311143059685389)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece790_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece790_q852_oai
