-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece801_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:53:18.443124+00:00
-- url     : https://prove2.me/submissions/3ae181de-03dc-4784-89fb-22d2b1c7530c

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
private theorem piece801_q852_oai : Chunk 57316008548 57406122400 :=
  certify 0x60006a00035d4bdcd8beb8a955268a063a2d0155a6ad1ce40800248000c16c17023ecb8103725f9601a2c64a6a4a0122fd7acb007b9f69f208f9a31d819a4d3224b464996e30c02b84240c1c3b64e1186040012400056e2c7b9eb9a9e2047b1405188ed92b37acebf4228065fbde57056af435f0c080023800097834144f19c4fe102d8e07917037bfe437987b1c7001177ee38abedd67e7d920142663b448db4b86af1402e7f6a38841fdb60498e0710c5b3b8d8671fef40800228000836734dccd04d76bc208067af8ef786a60d8c17c903345dc43a3c5af23256a581000430000da0a1fad05910207940c901266c93cbf1ae78ae0e38023af8014da130da8eec9001bf9f1ac1dd580ad6f381992a82639020007e000145656037af8d0c46b263807acd2b8fc82c5ea34fc9000021d29794e0b77548a04000f40001f8446fc29a90a31f85c7009b8cc1a46ab04053dc9200f0adaec7d694e49fc303c6e087de616b7caf8200edde79cbfb82fae3f02000760000bfb8d446bae3b24881b92017e5e9c85c8f76f802470059e5c4053cbc301aa1810003700002605d6dbd67fc0fdfcc5009a496ab18f2660e76e381c83e80848dd7d33e30c0e20e9e0a37eaa7737e06b8f32b6052ca3497fb240582ea1cf18961177604000d3ffffe99ff2ebab16a6d29af934027c6da3c41340857fe2800572255f40944a76410200065ffff8427106714b4ba6f278a01d6e1f828d5ed66d9ff240302dc0f8431387c918606abe270ea82370f264303d78640a1f80e55689939a06c97b0414c5c01daf40800177fffc1fd357361528ff92595960243c185c8aac1a0dd932403da3f9b61c7dd9bb60810002cffff7135669492c8e76272752c01a299d4ae8fac3ff9e281a36161c7f3227e8fd91c02fd435f017d0350eb58e01331bfc6b88890f81f140d0603cfaaa12d36e04000abfffd17d217aea947478ee821340dcc62e1ec138d39bd8604000a3fffc1fd8b3769832002762ccb032c8dd1c4e671cfbc5f92008ed8935191a5a2fcdb240d15f2dfaa7bbb099662818c6515a025ea3921b0c0d2e7b6d6cd4ddd93b86040009bfffb84fa8806a53e32901ac703012978ddea1e5871f8100026fffea49022e1434d95a7023c902d778958a99be42035f920192af7e81a3bf59e316cb00ff5beba0cc5aa1ba4a38100026fffe900024fffe7db83e45fb3ca28ef4d1c0c823b85ed24a663af5166819b4cdbe3f98c7df35a32c0800137ffff8000d7fff78000880006800108000e (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 57316008548) (instOfNatNat (nat_lit 57316008548))) (@OfNat.ofNat Nat (nat_lit 57406122400) (instOfNatNat (nat_lit 57406122400))) (@OfNat.ofNat Nat (nat_lit 738392090372655214664647293205953785663558908704718585424330848593912358161428450655761425823796535624084716951464392810819204975667143292408468532894811071897436568413603030308239166709537768913786952095857698165057078837040180003706943184939249688551983211364671349171170543376151375584428228981427727183018577640936980316455737582911615723976974956405392804107710350702180164547794126818008726433752723399045606240155126501412234821996694847557379692841040423475913980384592966064238732998193645248867219200724214544591481621252997713959728497134133936766813498853883149595639292731586194528848663301583020422032813376592374295317831743050449708549504010740438013565873476780502895761949069000651606857316817330825406922211181009673141586269777108984700016333750430711772583468454533085553591760734470742073668763326378057067310822027897270464343683454856643354845274841986276237340114750510481307695135164451919326838394136452586793672203046341353490751899790071070969125502680386982201858219255047349477466497847481277340181083272418355058751049308689570616332052235958984517584184564203013541833167570121907633375023887268744235465531495422824495163037607655429649005529224158594756328010231598632226448873277141172525450492652731720734136825576363743243998486739951412509093875876670449410151700200752800652005901380792316500270437932257609161996798655576482282003845968765307473560007861610346850386036267910662897690494051693744133952777453099187296272317046724562644815223926864936176066564256318169053758561513031755016100834558303562876697792260537658497294184390243182126891712029005777629221327890421663780812384392630612713600457542117920301732988045113522571989665962963922328785949437399044300218049890043672857502997695120491157627564416044830952764600356396182725436469704543731812984972072740251533831619354673809551738991553252939771888301025834508383540318215272495823060558505446581656714910774272274433388388322254515846708533726198501823201930455798584598721455185338493939805849439895260702449235812267166735359371447729023831007945532498133983108896671525213176394839509524072871652152802767933557168441266560218408285066047693246570854157308901414294039359389710) (instOfNatNat (nat_lit 738392090372655214664647293205953785663558908704718585424330848593912358161428450655761425823796535624084716951464392810819204975667143292408468532894811071897436568413603030308239166709537768913786952095857698165057078837040180003706943184939249688551983211364671349171170543376151375584428228981427727183018577640936980316455737582911615723976974956405392804107710350702180164547794126818008726433752723399045606240155126501412234821996694847557379692841040423475913980384592966064238732998193645248867219200724214544591481621252997713959728497134133936766813498853883149595639292731586194528848663301583020422032813376592374295317831743050449708549504010740438013565873476780502895761949069000651606857316817330825406922211181009673141586269777108984700016333750430711772583468454533085553591760734470742073668763326378057067310822027897270464343683454856643354845274841986276237340114750510481307695135164451919326838394136452586793672203046341353490751899790071070969125502680386982201858219255047349477466497847481277340181083272418355058751049308689570616332052235958984517584184564203013541833167570121907633375023887268744235465531495422824495163037607655429649005529224158594756328010231598632226448873277141172525450492652731720734136825576363743243998486739951412509093875876670449410151700200752800652005901380792316500270437932257609161996798655576482282003845968765307473560007861610346850386036267910662897690494051693744133952777453099187296272317046724562644815223926864936176066564256318169053758561513031755016100834558303562876697792260537658497294184390243182126891712029005777629221327890421663780812384392630612713600457542117920301732988045113522571989665962963922328785949437399044300218049890043672857502997695120491157627564416044830952764600356396182725436469704543731812984972072740251533831619354673809551738991553252939771888301025834508383540318215272495823060558505446581656714910774272274433388388322254515846708533726198501823201930455798584598721455185338493939805849439895260702449235812267166735359371447729023831007945532498133983108896671525213176394839509524072871652152802767933557168441266560218408285066047693246570854157308901414294039359389710)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece801_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece801_q852_oai
