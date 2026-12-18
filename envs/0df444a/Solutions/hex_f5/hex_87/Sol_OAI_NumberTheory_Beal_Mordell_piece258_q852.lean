-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece258_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:33:51.82414+00:00
-- url     : https://prove2.me/submissions/fd959012-45d8-4051-b6db-462af51bda57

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
private theorem piece258_q852_oai : Chunk 7577017564 7578211648 :=
  certify 0x10afe5ece6f3911ded2281791f95c4f7085c0010c095e88efbe16b4e8ba8602d4e71f80862a8cca71408002d7ffff9bf7fb451e68a6172459601588925dd6a0cf266824b019e9021211d38dbcdc1a5803deac54890a5653b1132c09baf082107e80275d86960422f978153951c632c30272a6be6e9e9cb19e7c6580fb36027bae59b0281544d01e906e4cf1c28532110e581d13067d0555e906d244902cb15cf5cbf8d8778819207f28022695595be1711408ea90b2a146fc2d1ede480b7f0be4fb494dc96791c035b3de6ec8e6c09794e4807aab9904d464eb4cab4900e4ca2d1ad59279d5b792038103ff3c2e66a51d87240f4e589762a716a936e280a5fe1a897801b53467c900999e86a70cd95eec96381b946e60b6f660f1d391c0d9c8db33b8246b453860322c1e225e5e683097b24061bb1a41cc75d5b488a4816f4f2193b7423cd4851c00f04915273888589ce281a2fbcff1086950a670c089946bbf8be00cdb078e0314110df92ae77f2f40826074ba0b21c3620b8e00ffba944b293dfd8f040928a2146b32b9cb7603f12af42931552cf0c30170a62d3eb7b5a509e1810ff32cd06669fa349c50229784995c8784d6748a05b88fe381d2b3d025b1408dba05bdb0c2da07da28115ff03c1f71fa9cbd450240a637b9f2aaa209e8a064b9e0ac9de96ad82c302588dd84cc1462cfde8a05609ee8a7681d2159430023f6b542e70fc0a46181a01f43e54b6891d0410015fe43ead38066aae180593a654901a2aae14102acab47e537befa8b8205aada557a7536acd704058469a2cf90971c7e0815e19ae3ce1b691f91c5016d937edc451133dd18a0400503ffffd22f23d7e0aa3334e79b3401298f115a7c8f860058e0396af419d89391fb3e53340af1d91208ee2a5978e6480b63f1ed472dfb6af651c0c2c98539c22a447a286068589c076d18fff9ba4702fe4aec2f3a87587c8da5811875005c8ea56a77b944d03966a65795b21bfaba18138120a854c9a59a580c9007568a24ed5f777d348a02c1c8d72f53ef45df64cb030c361a7cd3f3fced6b9203f7d3bd6ec1ed38974c7000f982c6a4191b2e07a38181887a6d894ae3895392c09e4df45ad33571c01659604ab601f13ef901870d140230a16909ca4a74f0aa481a198083d988b61d4ca49027f7ca68cf2f6a9d63b9206de8d43a659354d59040d4a2d733d5e980095e2804c4087b278ea8185cc50229d7c0623967429f4f258153b31d6b90e39528a31c09909c81272d09bde5a2809a55df49f8f37a771049026f7941cfff88e5996892015fb3de6fdbec8d1a8524096aa70fe72f8fd31f22811f5ff39f3dcc1a6f4f490134ec47d7734fd2843f9203cc0159f7d1a112c104703a92cb2593923d9d32e38164eacd7fb9ab779e611c06e5d58990c84772b2d8e063cbe67166a39718b7c70056f793e643dd3ce9a2381287e3b65b7981bcba51c0c215a5c1f0717a230c8e05e1fd7f12e00b001414702a05386eb7a796d1a02380cc634252d8dc6ad15bc903449e819249593cee5a3801f7794f7e3c3df98d450137836510f69aa0b762380b5c5ede3776f2ce42c500c8a1f708fb76fe37e8a005974e567837bf4065140800a6800558001480010800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7577017564) (instOfNatNat (nat_lit 7577017564))) (@OfNat.ofNat Nat (nat_lit 7578211648) (instOfNatNat (nat_lit 7578211648))) (@OfNat.ofNat Nat (nat_lit 18680147632863256716273307170592606233530542954046594266105718155681693651748567669581577711429396185220620703055419838782495489090641238719412879864740327782037490317383381902588548542956962533579712410700130710625118999740482294458190384482407255988102701625087495207271067217444440720921622446767605388900053933360952505155938507117686992092822881198285150909540239269706745003793512090234127772142334647021135132548969946602163268746674519699198477555378676282821111515891490983341356368900277731524969302679858420250648162508112182765057382516674816810563655656807916424024042127742554676351032573733865398954595707080069605055584476170524152062344515233370890230102360643276769415712261053349180116105897768845711575118543371812584380006392182512273823407913934002870758030111204965541803763834663834257925020000399723537866034929792880722759410767812698202648560063709881777359667502823523647712804278714595686528452211591471251626972722279819028371476681896962175835611493307006334218068665795328881916725800872461478460467527858928022991626156675732602229077813223097073067588590839931892202300031770443593320402040950459251066850829418191339475806222200006455646280097243507551313916400727175951877828074512113500366054586969359900935975404400841624846825165782475385470623016181907547886682109487259364330541138579716714953278749874862358291336301558599471865565657476971254235987483973203873346711609763920300265100579806507600801376636501351748172127240029342626384467546819597507299685700571593920099399162778665132363811107509457048061646268671106446973573894710199459218223585203803888891198525891240225872327307008838889803891841026400357215920674148518021479278545689700203756357588633330155394140144863651127221353433780564070609858414062468900713705914440870345961590166735835460521242023339812735017921812371564825943366808402081673324372379998208106451343646852252005939176202715032816938504853190065502429295506587390757460183746846890983552337994623574711299622616753070211410179731738031756262265035740472227841931633453266256518407552497652898755687262735342737411540085842305505432889036459711222085552230845399416398957026419920306032644363197441892729940489290423500294376384622663096602601179201769838244803183782479922791351506039839242550566660117306930153343686078814883679032781963731667819762483538851645453670005326215625167180966164125828776480847448271146881320801167902158633187388934461567681617702218393907623309590228670531246534275346186278524104580080828366188551197491847722337092711335816674049450106483286113090520402903581531711299150265200611453374162680370677886646334328821418515776957371412710378880959520429476299546786639304635970513810699755080130730348248571984073359300461713995869108478198197225156196854842848748603814184804258410481976818178365730861864566915073) (instOfNatNat (nat_lit 18680147632863256716273307170592606233530542954046594266105718155681693651748567669581577711429396185220620703055419838782495489090641238719412879864740327782037490317383381902588548542956962533579712410700130710625118999740482294458190384482407255988102701625087495207271067217444440720921622446767605388900053933360952505155938507117686992092822881198285150909540239269706745003793512090234127772142334647021135132548969946602163268746674519699198477555378676282821111515891490983341356368900277731524969302679858420250648162508112182765057382516674816810563655656807916424024042127742554676351032573733865398954595707080069605055584476170524152062344515233370890230102360643276769415712261053349180116105897768845711575118543371812584380006392182512273823407913934002870758030111204965541803763834663834257925020000399723537866034929792880722759410767812698202648560063709881777359667502823523647712804278714595686528452211591471251626972722279819028371476681896962175835611493307006334218068665795328881916725800872461478460467527858928022991626156675732602229077813223097073067588590839931892202300031770443593320402040950459251066850829418191339475806222200006455646280097243507551313916400727175951877828074512113500366054586969359900935975404400841624846825165782475385470623016181907547886682109487259364330541138579716714953278749874862358291336301558599471865565657476971254235987483973203873346711609763920300265100579806507600801376636501351748172127240029342626384467546819597507299685700571593920099399162778665132363811107509457048061646268671106446973573894710199459218223585203803888891198525891240225872327307008838889803891841026400357215920674148518021479278545689700203756357588633330155394140144863651127221353433780564070609858414062468900713705914440870345961590166735835460521242023339812735017921812371564825943366808402081673324372379998208106451343646852252005939176202715032816938504853190065502429295506587390757460183746846890983552337994623574711299622616753070211410179731738031756262265035740472227841931633453266256518407552497652898755687262735342737411540085842305505432889036459711222085552230845399416398957026419920306032644363197441892729940489290423500294376384622663096602601179201769838244803183782479922791351506039839242550566660117306930153343686078814883679032781963731667819762483538851645453670005326215625167180966164125828776480847448271146881320801167902158633187388934461567681617702218393907623309590228670531246534275346186278524104580080828366188551197491847722337092711335816674049450106483286113090520402903581531711299150265200611453374162680370677886646334328821418515776957371412710378880959520429476299546786639304635970513810699755080130730348248571984073359300461713995869108478198197225156196854842848748603814184804258410481976818178365730861864566915073)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece258_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece258_q852_oai
