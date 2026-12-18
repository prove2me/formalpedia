-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece472_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:41:34.154751+00:00
-- url     : https://prove2.me/submissions/70999890-8fc9-4b37-8d30-bef5cc247d4c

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
private theorem piece472_q852_oai : Chunk 19274551805 19280671048 :=
  certify 0x9b2c7d96e62dfa54ee52400d0fbeb8f2e0bf50a98e045452ecbe0a710763f00fc8d19465d6dfe4cd238084a92b872269e851dc5009ee649677650d209e180324866164751da5bc101a7d8a07cf3e55f06199202aca2eb367008b9edc9cb03a3a40df015da78d7a01743a295959e527a3f03f6ae097d8126c2dd8049a2a6cd6bd18493d0313673e9e223a63d5229201b3925b20174f836f4080053800112bb6d627e7148bd219f960066dc947df77077948c7009c1541e70cd538818201b178e3364d670312c30155cf5d6eac832623e1819ac5cf45177cb9fbd00c2e9e499077f31e0cee58050eeb0730c77beb9012ad8b5382e47b85d81b6a341cca573d693f0c08005b8000f395e004fc7db704a550960503ae591cf8b8e1d9b4700b090435c44d56e04fe380bd70d6d5eb704cfaec501d40336e39357b91ba1803fcc3a89f22742fbd007f987513e44e85f7a0210b062f6363101e9aecb0033e136d85f1f59b81becb8e4ab47aa3500e19e5e07acb81f158c69a0718751d988a54b37f0408005a8000e693499c5337437ec71ce680debd5670289280fc18c903bb98074ce7b391b6d8920236d2f078b71b9adf6fcb0143094f4ff60ef25266380acc2c25a8c671e25eb52c0297c9065eeab280556281b118231c7ea698c16d1c0d695ac545ef5abb7607d61567adcd8eab14f1407ce06b9acb08b141c78e0467714263f26d65f271405dee7edbe09af57458606f022bad2b2315e12c301818066725cd65eecd004fc0253d69a058e9cbf7e081a995593ac04f22b903a48db7bf7825bcd7a069d0c1578163a349bf0128a85e6d3551ca37a061d528cd08db8a7cf40325a119eadc8f757603713985abc390bd42bc700b1f094f25ebf8172019f419ed50c5978425bdfcf640f33494f090b6996df08f0ce8854b31f0ffc300a1a86a1d3e6dd0a1e6b314b2010662587719aaf47441cc72187c3b6ab419a02c047399b2004d837c300e4150cec71da92579ed9a0192fefd82c3aa68225b8ae57012c1caee87485bdb75b6adc758992548e29db2c050600be5e2a506875b2ee3e6e463a371cf2be369200c5b279863ae98912b794f03207813851d9ae69cc9ef5df77c77a218ab140340e0550d1fc4979ab3a443d86be8979ab79278e01beaed7b212cc8719a280cf640546d41cae91d67d000b300018e040ac8b19ada77aa7490155159daecde8ed65f818dd485dc98fdf3fa70c07976e0d8cfcd4ad6581a6806c00c4d818fb7a2e3c500a82be07313040ac09e381977f0b540ecab4800578000d8000c8000680004800028000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 19274551805) (instOfNatNat (nat_lit 19274551805))) (@OfNat.ofNat Nat (nat_lit 19280671048) (instOfNatNat (nat_lit 19280671048))) (@OfNat.ofNat Nat (nat_lit 32177024847298491185777250123588800170482638033343169984707201243332173246085258629250951114002373786352436840481059294813450339831924657372828941575842806533839176225347920440938343834910729002193661217432730359563819315536244791559452616626386165220030058855939861819208627644153220196218583257210166988539646819517461200658214668487544009950029008725899337801996029186860233729597244131494491002635552231859375393239369611440961615268209707150681871965893539525806891742813834147712444723443496175155638024050269017071746342177103590303175746397234761326179264149225670913530725343933799078347654120671487884705998163585245199593269523803021881508840484413800739850278479562731076831006539011733909259296585897874096493806502936815081343476639162626460253797351736633004108432276951824104210393188205593237877444138454845901839312498400351449402184066335897929679880043806732090752358616700172011489915724398209186277660886378854108757087374005405846893225386990777756377190011415683062929818962787696967860726703986334285161732512611626323043597919337971678724179960322987315358517648573434378964641644389805684087382460630534122318547143056904425116627005347411547816436243182425194012616148061796096331884076712787585716611498442098451509495714908875098072765911853973414010466359968295075287918963684603224114395722649434653374817449744676056219690303686122645254542892524884787166615056585200494057743828440565306643786951568504164094104090100970365241572368274891410700728238358455865158172006442892299572456065992574772536862190669286919117983546197566011558851437909144316767650143726397797466484795451276335203132147302149713486629012686869869826513341115556264993206654942127715227611499357155019133684461385311383687790876924612797750759973809821431793914812674612307555513006627810453961336726801507060816276184737962976258498821069182090610942147383631965633323582758689472884509989859060562159844015242432799307750992911693650533669290053014154799006792766556437620316363165639594453840079615734993623089184143658616621745118086814679764476283457888346615840877318026932714929198674326237176862702859630501565673893625619544382031871958596771387100090140768931484509634003319176458465551758950757382161877863435078684137865071280280788533252) (instOfNatNat (nat_lit 32177024847298491185777250123588800170482638033343169984707201243332173246085258629250951114002373786352436840481059294813450339831924657372828941575842806533839176225347920440938343834910729002193661217432730359563819315536244791559452616626386165220030058855939861819208627644153220196218583257210166988539646819517461200658214668487544009950029008725899337801996029186860233729597244131494491002635552231859375393239369611440961615268209707150681871965893539525806891742813834147712444723443496175155638024050269017071746342177103590303175746397234761326179264149225670913530725343933799078347654120671487884705998163585245199593269523803021881508840484413800739850278479562731076831006539011733909259296585897874096493806502936815081343476639162626460253797351736633004108432276951824104210393188205593237877444138454845901839312498400351449402184066335897929679880043806732090752358616700172011489915724398209186277660886378854108757087374005405846893225386990777756377190011415683062929818962787696967860726703986334285161732512611626323043597919337971678724179960322987315358517648573434378964641644389805684087382460630534122318547143056904425116627005347411547816436243182425194012616148061796096331884076712787585716611498442098451509495714908875098072765911853973414010466359968295075287918963684603224114395722649434653374817449744676056219690303686122645254542892524884787166615056585200494057743828440565306643786951568504164094104090100970365241572368274891410700728238358455865158172006442892299572456065992574772536862190669286919117983546197566011558851437909144316767650143726397797466484795451276335203132147302149713486629012686869869826513341115556264993206654942127715227611499357155019133684461385311383687790876924612797750759973809821431793914812674612307555513006627810453961336726801507060816276184737962976258498821069182090610942147383631965633323582758689472884509989859060562159844015242432799307750992911693650533669290053014154799006792766556437620316363165639594453840079615734993623089184143658616621745118086814679764476283457888346615840877318026932714929198674326237176862702859630501565673893625619544382031871958596771387100090140768931484509634003319176458465551758950757382161877863435078684137865071280280788533252)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece472_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece472_q852_oai
