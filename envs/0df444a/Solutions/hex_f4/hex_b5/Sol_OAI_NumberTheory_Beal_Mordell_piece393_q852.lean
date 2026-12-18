-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece393_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:52.895749+00:00
-- url     : https://prove2.me/submissions/42a70666-c51e-4b78-bec0-0c2c10d93456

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
private theorem piece393_q852_oai : Chunk 15194755328 15198392393 :=
  certify 0x5fffe9fffd15f7445b54b3d83fc706581759ab832483b35eb9bc90107dae2477c11a43e069204ab869abc44be13d25c700c723a37f700317b0622581815534e35e240f219b72c067a0a58227ad52f86ee480d67cc4313c2440f16c5033ccfd3cd86bba48bcf9206db5a8292d5cf74e99c7032439507e979df53a499201da8b127221cfc566ac70142cd2a84617977635638185ee388e96e5f298d31c06bc9f852fb71c633e22818e79956a0053c435b0c0a93152eab81a249f438e05c4b00f4d83115118b140927edee93c633c485860694ce0ef848e0bfa1c3026ee6f4b99ec3ea576180b30c40e514011d6ec0e63ef16b16a525497e01c9343c120cb35a7d2c703b52ea637c505f609f818a4697cfc712856805c9031f79d16114c00f77a060a9111c23935cd0aec7028c6e984dac16b75d818ecb7a461977736ec0e0c6091eb212a057606b2f5b9d78e722640f9cb0288d975e52b55ef37a05561243b45a1bbd3b032167ef5114831b9636381e9dd11e7d1c4a06ec0f84e2ad94659fa7c118e05b165d20d72aaab6bf02a78afda91fa499f98205601a87d3066a0113040fce3132d5e21ae4d7e0792779ff28e78a887040c9062f763e7feb31e0815dfe1c3d630796ecb0c04e145fcefba52952a0819143d9c26f432c58f0c0c5fa27658b7542117e2818c80fb760530b351ec500dad9e62c32b63817e181dd21ac93105535ff7c503be89c562a29ae1ba88a073144cb1773bf5e96c30399cdf70674f6b9720605ce514c941bdcc0f140c37c0e4144e868b5318e051a52b27ccb2eb60e5c702d0a7010be2aaa2185a381ae88dd49467907a14103f07176fc096fb475e18080c029414545bf0dee56a081f4e2b5bc05f11e75c1000629fb4d6e30430d78a0357e0af8e5bf2705d5c703934ab50b65283cc161813f17fcc09766a873fb1c0df32cb681143f224f78e06478aec14bd7cb04e3140800697fff38006c7fff3e8dce71738ad558f6aa48165406db86529930439f2c09ede288296a56e625e2814f7d0478fd62638cac50332f79809193b387c163810762fa9f39b665c65c50320b82af42510da8c6181fa46fe229b2a25f6fc0eebed8a512ada1e49c59603e013d0d790b64aaa35cb02edf15c873eafe9eb8201e7888420398a6d40c92292328a567516e6281ee77c9f6f180b51ad0c0e0f1dd4afeb8ffcece28057ef567f2f81672fdc500e088db6a38ee9627a053ea62a35622e3ac079240ec9625bc28d600f66d8e004da4a50e69495bde1c701c8e569f5382ec30326380bd1d6e14f57ab7dd451c08006f800017fff27ffed80002800008000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15194755328) (instOfNatNat (nat_lit 15194755328))) (@OfNat.ofNat Nat (nat_lit 15198392393) (instOfNatNat (nat_lit 15198392393))) (@OfNat.ofNat Nat (nat_lit 25234621517531908510361392753452133868570313658362423114636264156209507732313909081070357963984921751706323390052660080437044405889703290176475148516810667754189028692054167147994903290946471668746425708350614030735070401319894350874467811805998125475488796563015833042754999815353708937971235735577859340114293915503654952189479545491761982979761182910392208938041624125689988698116311384160701750164901261260640085027275471420774327342389640183715115599477630405039656035877202301490706435194651721873836865778905749089408770521186945706333952259019637431619752813453134607603643016686277390246183947957737204454261495805094077185977196987618315589762808458418986416271680831271073909227656778156316220385112411741828563047665646732464381015801412795720021451501200893922387288754849542239349316625897224494187492912754372467955786961574960087853874644570533547259558750591052432877859755802522084702876976744873226319230203942070562483104552325148171923555338798105468057430775799446874115359909803423069737260118154770714240670527374814055579729207793175614301587476971162393918255613313488876446809614064201287522703646959134929930404136986884006078437209765606192775266119959519639744570992872125955203412428804582603295724212131724535910477791247784549959621290529792617361549204441145307721976260674009301261641167796964981135369700896277923052795548319530092081979915566558010222549657455590113587420825301750968470914257690949620074272113503008378458082219168421917458512191555227493297582565236224586442888275406601295158196509932245855368883812993551150919278552504827160558929846648957130870807819162384756409226882748439743834877189161073112467837432261792594123070470584632002278123259425023768662503131871480124027284515666702848666408701519147071187859007663507497863991758234612746414400860254735184046751672359927954540947081203998215574080652206972173738454333953940703337865832709114297096431227487333836743339867393891693302684471516642862476764820080279731753227012166250631963924282726546255675341788569420939820133441593150705744409085905746762224601294706899077504118265850394231277762960914859168775756585701795732181208481342558046313387701614849782432269482285416297307479779142328388340553866098023320375526476272906523917654718808052417797631494624038617091) (instOfNatNat (nat_lit 25234621517531908510361392753452133868570313658362423114636264156209507732313909081070357963984921751706323390052660080437044405889703290176475148516810667754189028692054167147994903290946471668746425708350614030735070401319894350874467811805998125475488796563015833042754999815353708937971235735577859340114293915503654952189479545491761982979761182910392208938041624125689988698116311384160701750164901261260640085027275471420774327342389640183715115599477630405039656035877202301490706435194651721873836865778905749089408770521186945706333952259019637431619752813453134607603643016686277390246183947957737204454261495805094077185977196987618315589762808458418986416271680831271073909227656778156316220385112411741828563047665646732464381015801412795720021451501200893922387288754849542239349316625897224494187492912754372467955786961574960087853874644570533547259558750591052432877859755802522084702876976744873226319230203942070562483104552325148171923555338798105468057430775799446874115359909803423069737260118154770714240670527374814055579729207793175614301587476971162393918255613313488876446809614064201287522703646959134929930404136986884006078437209765606192775266119959519639744570992872125955203412428804582603295724212131724535910477791247784549959621290529792617361549204441145307721976260674009301261641167796964981135369700896277923052795548319530092081979915566558010222549657455590113587420825301750968470914257690949620074272113503008378458082219168421917458512191555227493297582565236224586442888275406601295158196509932245855368883812993551150919278552504827160558929846648957130870807819162384756409226882748439743834877189161073112467837432261792594123070470584632002278123259425023768662503131871480124027284515666702848666408701519147071187859007663507497863991758234612746414400860254735184046751672359927954540947081203998215574080652206972173738454333953940703337865832709114297096431227487333836743339867393891693302684471516642862476764820080279731753227012166250631963924282726546255675341788569420939820133441593150705744409085905746762224601294706899077504118265850394231277762960914859168775756585701795732181208481342558046313387701614849782432269482285416297307479779142328388340553866098023320375526476272906523917654718808052417797631494624038617091)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece393_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece393_q852_oai
