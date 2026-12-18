-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece766_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:51:40.456791+00:00
-- url     : https://prove2.me/submissions/882bcfea-304e-40e1-b245-24b9d20df267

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
private theorem piece766_q852_oai : Chunk 50616481744 52516302084 :=
  certify 0x170c0a21aaf335da7b78e01e98c689b97f472315c70200041ffffd838f5182c9c9e8d1a1e581bd1fcb72a954ae534592c0d13425c5b5ef0dcc99296068662b9e16d2697a5ad240ea44b9743d15a0a3e6a4807fd67ad139b3e62853f2c0324d455b8bd6e71dce2481b6d5678b45be0ef441036146d84642ebb7fcff6581e2ca596f4b5de38bf792c0aa94d4094e27ddf78da96063d4713e1d78e928ffc70200099ffffe000a2000172f08a1fc0b5195dd9ae5817222a4c93ed3b281b612c08002a8000e7fff57fff0800017ffff8003a80039800378003680034800332347cbea2a687a1f4efa680a0c0d382458ddbe8ee192da48100071000606020ef70c4d526bb3b1cd022e7166bffa1dde67fa9204001ec00172f81d97fd50ac70003acb00169980e069572a9c679204001fc0015e99c88912033b2e0825cb008e2b6732f8c8c89068e5819227fdc4746a80de09c9012555e5d347b716d258a01ebd713cf6470f9c691408003f8002819b5dafc24254532282960740bdb83572a8859304086ecb0493a8cc9e4688e01c19163745ff164fbd52405060275e36a8b8af515d751408003e80025037ac12194c7a4dc810007b000444e061a4f31afcb0ebd1c070353270a6d1bb2ae579604456edd92e3f59b206d2401d7b373fe48fb37acb648051d3a26895228586334900f8918349e0fd87efe8a061bb30000c84ea04bf00a849a56f5a4c612d8204001e400100977ee04152f8553bc12402f21088f6daf52397e04001d4000e832fbcb3239082e8d4302000e20006aed8210aac8b7aca718a00c318a405914f446f9470382133fb2d28c46a01f4331de8ae6e8d0704043839ab7f4e0d491e810006b0002e4dbcf3f2f215381cfc0300f516a607ba09da860524d1a0999d3b9fcf4038f42dd6a820b70bee6e6804c0db8468c22d3c6fc0800338001528d5c7a51e2f3f40698e06b638d7e9fa26e93b02000c2000495341cc481841ef84ef65807cc1a3d1287c2d564c92c03e293ec9ad89254c9da480633efc6b5a26c75eff1c02f4b8a7374d5fc5d268e01dc1de77b9a619bb75b74f0172bc4d431ffdbc2a820189c256b0e597bf9f974b006610c2b202e9dd9d80617004c3ecc8fd6144502000ba0003f216d233ae06022e28b658073805743c1ff1c4cabc90304561306f7a9b7beb8a013cc31f14b27f6d408002b8000c309794e8f3447429e8601719077464a5564af4080028800178001d8000a8000d8000b8000f8000c (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 50616481744) (instOfNatNat (nat_lit 50616481744))) (@OfNat.ofNat Nat (nat_lit 52516302084) (instOfNatNat (nat_lit 52516302084))) (@OfNat.ofNat Nat (nat_lit 8739848334797733501695797198036152347188780849146333342754268490648400346012102693017164914412911765457703683769124231695278707583658289021071732091084431957034529167794912480023245176251572240045162174775603556375218126033907047786861257759751459686257946523770718213713556814870942002525636442639384293873880998991843456449441748291406643617889837263707844844790054921961880495111279408460107156611378756309130009873831622866666901286386738721387941967210610178122682829301784348213930394921485625895174516707253381057462332609259429893486594606116294287942301144658955451375412816794672068765734230365242948112546113335698413176670619432293604599439361472174800579730466666208971748345795049441750487990913693429705036224214656030359899627906580045084477424268992703922607308256823689757655932183195239358170055067246964392057908155232090558527214826451613145103427928193114338116685728405300831958168451430898063687709363192231942945364966676514045955307887602061645336894013787629721745436351848039637379482022981450825884197866057000213241015222566719410858303173807895826428852206868033993289873580405218105290376122587081461944020670110918940408602520956147308632690041325745228301751139457466576041587292609614646210945605580043078343936807253007043204722969283246902472913842366717975982137425420578989967583412766286623287703740299789032410720949977747697613267934793215342429420082731076074027961599249617082327490197613263463498644993970378074070334580136094962186399385922432018957943173194821323130307554714960879384217498126338147347456784533418899477528431693071840104805297479763967199542971926408241467003950792699425858959476370688691734174606197465075641304605691932961845017390828992165579308493595226568714565458227443500461405527287647932984124285867181119052210969903562025143122085714446546523957612194642558802915398443624564750873814568527189543811078649698256245044460807778379083743463433566264587599775648269972288160488770458234421859989339418732117743792560014124614370419697936320474968709884128792374540539439865198651696506118936644450774842006392128047808265901662144422361057615552761971342686220069258545630724377542668) (instOfNatNat (nat_lit 8739848334797733501695797198036152347188780849146333342754268490648400346012102693017164914412911765457703683769124231695278707583658289021071732091084431957034529167794912480023245176251572240045162174775603556375218126033907047786861257759751459686257946523770718213713556814870942002525636442639384293873880998991843456449441748291406643617889837263707844844790054921961880495111279408460107156611378756309130009873831622866666901286386738721387941967210610178122682829301784348213930394921485625895174516707253381057462332609259429893486594606116294287942301144658955451375412816794672068765734230365242948112546113335698413176670619432293604599439361472174800579730466666208971748345795049441750487990913693429705036224214656030359899627906580045084477424268992703922607308256823689757655932183195239358170055067246964392057908155232090558527214826451613145103427928193114338116685728405300831958168451430898063687709363192231942945364966676514045955307887602061645336894013787629721745436351848039637379482022981450825884197866057000213241015222566719410858303173807895826428852206868033993289873580405218105290376122587081461944020670110918940408602520956147308632690041325745228301751139457466576041587292609614646210945605580043078343936807253007043204722969283246902472913842366717975982137425420578989967583412766286623287703740299789032410720949977747697613267934793215342429420082731076074027961599249617082327490197613263463498644993970378074070334580136094962186399385922432018957943173194821323130307554714960879384217498126338147347456784533418899477528431693071840104805297479763967199542971926408241467003950792699425858959476370688691734174606197465075641304605691932961845017390828992165579308493595226568714565458227443500461405527287647932984124285867181119052210969903562025143122085714446546523957612194642558802915398443624564750873814568527189543811078649698256245044460807778379083743463433566264587599775648269972288160488770458234421859989339418732117743792560014124614370419697936320474968709884128792374540539439865198651696506118936644450774842006392128047808265901662144422361057615552761971342686220069258545630724377542668)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece766_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece766_q852_oai
