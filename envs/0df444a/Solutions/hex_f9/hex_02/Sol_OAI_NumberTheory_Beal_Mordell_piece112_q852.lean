-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece112_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:57:07.409484+00:00
-- url     : https://prove2.me/submissions/fa1736e1-6abf-436f-9931-e30d61e57e0f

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
private theorem piece112_q852_oai : Chunk 3801413688 3802070884 :=
  certify 0x3390ff50e863bd18270b2c092987d668f6c339b7e048d6d4e7ede4f4333f0257a0662aae7d3568166a066ba5ff66488f98e6a7ff9a5740b2c9b329a72bf0763caae049140025c3522f3f3efdf0503ff26bcbfa7203e0a07fe4d797f4e40ae03429c7c3f4d1918604e6597e06dbd95eef54702690b854c570afea7a01d4c33a7c07517ec50409bc473227a202242938e04fa0db05ae507f9a5cd2409ff547c8bcfd44e83a280f0b9fe8ff013527dd91c0ada70c6d7f6e369c813a17ab28da9e510699acd022510cbc98ca7aee83ae9a05c4f6d14c3e27ba4aed4b02d4264fc8bc2d5e75e181197ac1c0e73cc0f835a53c0802be8023784193f10ef5a1b6c0e8a6812a16c6e59ee36c019becd026974f6fe7e7bfe1c66a9a047772d6581bd167ee40cb01cc35dc95558a31396f920488bccc07c82bba267f734094f5b3e146d8699e8ea9604a87367096f946441c52409f92a7dd6ccadaee5f8e0488afb253dda9a2c80984f02990e50fb525f0f958205050704dd9dd8ee21cbf3409e5dd59ca32e020cae19604f30b3aa7d7fc76037140735fbe0b42b6580ef6a25ea812889686eb1b35863cf650acbfbe5043d3ec039204f75ed2fb70670500c74b013a6d249565fe017204609a010f4bc57444933340ab13f2b83efc1895422810fb7ed9bf295fe39b4501e671e8f561ab2e55b8a04bb619fc4e3bdbff8447003472f2fbd2433f66e1811c9a2ca20db29a4d1c52c0918f499ce1328ca59b466812a9d891f07695af9aa9cd026fc6debaec26bc80b2d9a02384a2b55668522454524071e42e85f3330f877479604f7238ab4eb9e9ff731734080326802509616ee97a7728b62e352681449e1687b7de7e27931c0aafae812df7286c74a8e04d13cd21cf2024ac7094b0232b1d60a45d3df3558a0510e6456271043749ed2409307c4b7e0c40508a0814e27e81e87358693d02c7367959eaba664efa3810d56eb8871d5c421551c0c3511a7ece92b56938604e59ab096af5293bb021f5cebbce16642328e380e72046cabc8b1d71994097d902536d7c7d4d28ef379fcc1041b774f4fe10962655302583d3212daf13adfe8a04c7dc4c3fc336bd3b02671e95e94bf1831d18703ab9443c4d4a2f0af2e65749aa74d4b6c09233ebd633762aa8121f7822e16b5b173cfaa23f24adc5c5e81728a04a0e08d6e1f8d56e504099a6b5c9335ef6b7f3126813144156b7898b74cfc089f111378623d6409de96050368ba0eea87588ff14080339802bf7ffd07ffcc800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3801413688) (instOfNatNat (nat_lit 3801413688))) (@OfNat.ofNat Nat (nat_lit 3802070884) (instOfNatNat (nat_lit 3802070884))) (@OfNat.ofNat Nat (nat_lit 28579525949824679597030587533179106829019553282992366042120943846623232388897983321630571825030258477728438267523902157730717478644431866842897864338957803742112405793492117997896092516664030946594946611816534352131830525618106351862519608111523275379935205753811223387921052341396439364145351987629272002207678830178099798623448013015312975455411539507520294549065681016876141654870781017132516333117255917175061471235939164365843648773079442460411153310766004533247656759175365170431477050153812516734098477965028096254693283246697471255751183849787365338122179848177330497117421634453450601298372225236112285421568302737623152163826285504143216942242740361682163933114764594798486155992802063580735684442859714625888481981411049206331817240401092802876887831101479911714064409467932444299665624105595457575657535269704748158794663204918766543560987178791023496887591604477804036763081723801824538772195759315001391590209309277744746616898667681253083926384389422927433338472402353804457074542607361954239866907485282422111669012297736267211115876998346621572924961523483125482028362734670610419599299392388365650634051865709421595075694588280827199860215508753622948650439889627058310655493145767194676129315376194314151447193216360277659251853971667006547916883125322449585576319674039065880325482841079607368331016231291309710883844662560856320963507658007843964368754460549007845049972790812003282115580675815971620053911087585175635059421237084777560347899044241554035368224240710060028533303366447725933024738106214767081003981125092369491952134991720725942772110364861142653039574963764802866423238721715686319540014917148095092562529378589397097216371777926985777508360191875200369457903141470252743236039852814201086164417792104080582792120608263622592372677814290046264075033822211015857530477638413142963081870334560898500425617726056878721610658480228835868946988770437510835160098855385498362565475650109908798005261456523218932712914446734911642414385023565218058239716956867301643389783663986850701555207708706762258637903666504294783057904109855374730814461196201558577469316206081576902557066167899205840747463909079193730649275951315783271672178282291080451101847231301343552829135519744) (instOfNatNat (nat_lit 28579525949824679597030587533179106829019553282992366042120943846623232388897983321630571825030258477728438267523902157730717478644431866842897864338957803742112405793492117997896092516664030946594946611816534352131830525618106351862519608111523275379935205753811223387921052341396439364145351987629272002207678830178099798623448013015312975455411539507520294549065681016876141654870781017132516333117255917175061471235939164365843648773079442460411153310766004533247656759175365170431477050153812516734098477965028096254693283246697471255751183849787365338122179848177330497117421634453450601298372225236112285421568302737623152163826285504143216942242740361682163933114764594798486155992802063580735684442859714625888481981411049206331817240401092802876887831101479911714064409467932444299665624105595457575657535269704748158794663204918766543560987178791023496887591604477804036763081723801824538772195759315001391590209309277744746616898667681253083926384389422927433338472402353804457074542607361954239866907485282422111669012297736267211115876998346621572924961523483125482028362734670610419599299392388365650634051865709421595075694588280827199860215508753622948650439889627058310655493145767194676129315376194314151447193216360277659251853971667006547916883125322449585576319674039065880325482841079607368331016231291309710883844662560856320963507658007843964368754460549007845049972790812003282115580675815971620053911087585175635059421237084777560347899044241554035368224240710060028533303366447725933024738106214767081003981125092369491952134991720725942772110364861142653039574963764802866423238721715686319540014917148095092562529378589397097216371777926985777508360191875200369457903141470252743236039852814201086164417792104080582792120608263622592372677814290046264075033822211015857530477638413142963081870334560898500425617726056878721610658480228835868946988770437510835160098855385498362565475650109908798005261456523218932712914446734911642414385023565218058239716956867301643389783663986850701555207708706762258637903666504294783057904109855374730814461196201558577469316206081576902557066167899205840747463909079193730649275951315783271672178282291080451101847231301343552829135519744)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece112_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece112_q852_oai
