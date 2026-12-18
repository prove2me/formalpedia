-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece224_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:35.220104+00:00
-- url     : https://prove2.me/submissions/cc448bf0-a4c8-417e-9c53-9566d0cdf0c6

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
private theorem piece224_q852_oai : Chunk 7557802332 7558932256 :=
  certify 0x1f91abc141290cea0308e0440f03c89dd85d5af4069de073f01263a39e806e2ce0552bb20d23d0196af93ed310867ab32920744df96f9cac717d8d140cf92a2c6cc24ef67604ae38e8c1f907d69e432408b369538b83a46e7e88e0340327ee4639dc3700fa4d8426427149788b92014621d210dca89f4f40891288bf4af99791e81b1dfb7d4bb385c63d01dcdbd9bb1d03a45d81028488ae9387750bd025f95b2927ec03926ad9206e8a3667c907da2bb0200045ffffd8693a9fc11db91945592069d455c66575fa1f4fc70320cdcea9b172884f78a04dc7ed2f5023767fdc302894d20d0bc0c28343329a06a6050fb56d847baf40b02e5b2f03e32535e81297e82e01f49eb3e80fb3c0ba33ad21332e12acf8604cd4dca43e1ed87c2dc7019ecd342aa303cba5a903a2060be39da70393cd37da8c51ce0dd613b0e081776356bda7abe99af4fe4ad9c0e5d175d32e33c887b31436b09038d9b62886eb0bcf3440b6a0fc4f09e1f4dc7fa97a9072e301273b27fd3c05f7b6b047ceb12f76080fdc54591b72e073f2c50243c449bb28cd62720649399f1b2481611243240c42c95a577509bb5b9e48188239036aae96c33d032b73f954aeeda7ad82061c6715328cca4b7bf03c548119e9d52dbaca592040067bffff9bc15590ff020bd5f9e4b01818bad211c5aadb78909a01c7f217eff6cb262a54701eeae0872a4fe4b9a6cd9a04591f96d39b2963764a534089ffa8a90902373029f668197eeaa903b8dbce99132c0df9013bcdf945cd8448e03e40fbc0798514dc0c553402e2807065935a67728e4813353b6f9fe2b85dad094d03d7a09824ab7858147c92051a08c88254e3fe2c5ecb031b27e8add408e75d88a0684311fc3622a73b3cd24048febcc63352a20b9e2818a5ad7609f3fd9a0a0c9034a34b30b2d4c083282065068f95fd36de03c43017ed1b973fec4205d223801da6f1aac57ba84c90c06fcabf9db45168361be481ffa6e8dc34c1886b491c09f00d6b9bcfc8f7ad0a4814f21d1d43baab81e091c065145f81dcd1be949f8e04cdb865ebb32379c9d72408a76d01bedce1555e8123f23a2f6a62272d58c9031a17b6dcfd9aa5915a381082125bcce1a2b5010c07630831d76ddfd4fe2281b20a01a12a8c61f7dc502eac0753ae9702a57b23807273a93df20549e9d0c0941144995576bb6f46281fa155e7fa6c932b4fc0800d28008d7fff47fff0800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7557802332) (instOfNatNat (nat_lit 7557802332))) (@OfNat.ofNat Nat (nat_lit 7558932256) (instOfNatNat (nat_lit 7558932256))) (@OfNat.ofNat Nat (nat_lit 9443882331151811941642443480931253012752238471224994355752889511952512594784351741854917613045542268856782999786442459160741017811529564979268951026328036050824970930822716318963488382598301966184888229797506211094828421439322388362694222914899084327986513798845428204367113802747056799167510334454368055799431595793247833008699391537028558366638024377319681948025198343200582173814211391013898914450172479210910726463504806045809881482560349708585855675320250318553730798718705050936383078859834033256659258587803429289173762746979931690784990343899271922088691746712652069023862241356011662087363439158382775224716711520274849131098055951235644202170369115783706645973583195415278601759494113980567251748189603399529405527955803602288043860077209405868935163674818942969474916999043740500330217050755311156968739746960441288692430517930814317368879939460752886574212602935672903115310994749954541230641572346285365474987022172923520254310299734002222086136368745598095208116743920229945715081762774425885886312040542537276337759085928574302544414076107015066776429864876014629837490003932292954117813662804290093855008564104049822641230282233179928495193491650439022394682892835973412968346130593866613200878605164131689553848804949200117087247036728503612581731332777525702914761552591412896319179082184696420949218384781727422600006258913321704219457297041586683674068405573821255595820097700182180229800306445185345064461966857212355286477001073334248253022281395708817522173387795584325581199081648746550577071195456595765521541286810413845945374006408147434478697412829191922504756706440004849147131975242803606267958887226476871145050131815782039208897930178340403207473980047546075498618606873239288129086404783642938573089022222245714212441668360561271863844425850168422701842933153521396244010648518831999603615726472949521739700349012747796481363075703495121754951974684979231438577295391226595707318272650389217199971092365129184171368960554082382424667588973449822427566649918598770691844909145483029306128269333046668414044461383447631088881412507117190585686758486610380135734267871630305502356504866993970085889) (instOfNatNat (nat_lit 9443882331151811941642443480931253012752238471224994355752889511952512594784351741854917613045542268856782999786442459160741017811529564979268951026328036050824970930822716318963488382598301966184888229797506211094828421439322388362694222914899084327986513798845428204367113802747056799167510334454368055799431595793247833008699391537028558366638024377319681948025198343200582173814211391013898914450172479210910726463504806045809881482560349708585855675320250318553730798718705050936383078859834033256659258587803429289173762746979931690784990343899271922088691746712652069023862241356011662087363439158382775224716711520274849131098055951235644202170369115783706645973583195415278601759494113980567251748189603399529405527955803602288043860077209405868935163674818942969474916999043740500330217050755311156968739746960441288692430517930814317368879939460752886574212602935672903115310994749954541230641572346285365474987022172923520254310299734002222086136368745598095208116743920229945715081762774425885886312040542537276337759085928574302544414076107015066776429864876014629837490003932292954117813662804290093855008564104049822641230282233179928495193491650439022394682892835973412968346130593866613200878605164131689553848804949200117087247036728503612581731332777525702914761552591412896319179082184696420949218384781727422600006258913321704219457297041586683674068405573821255595820097700182180229800306445185345064461966857212355286477001073334248253022281395708817522173387795584325581199081648746550577071195456595765521541286810413845945374006408147434478697412829191922504756706440004849147131975242803606267958887226476871145050131815782039208897930178340403207473980047546075498618606873239288129086404783642938573089022222245714212441668360561271863844425850168422701842933153521396244010648518831999603615726472949521739700349012747796481363075703495121754951974684979231438577295391226595707318272650389217199971092365129184171368960554082382424667588973449822427566649918598770691844909145483029306128269333046668414044461383447631088881412507117190585686758486610380135734267871630305502356504866993970085889)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece224_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece224_q852_oai
