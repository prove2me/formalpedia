-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece577_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:45:14.1047+00:00
-- url     : https://prove2.me/submissions/f8dbfc08-f051-4e10-ace0-1af07646b6c9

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
private theorem piece577_q852_oai : Chunk 27195434764 27210217352 :=
  certify 0x4770b49482bed87adf819491dbf060b43448ef1c03c2b3b9ca3e48cd760400113fffe65d2c164c78ff24bbe84b01c6ce423aac0bf05d4b99a07bc18be8df0b9646991402a61460560a59b52a199606452c8a93c4c01c31712400f4022e7af6270a0822805d19d1b33d96202efc0ab573326f11c03bdd2281039e78aee6543242c1034cf4bdcb61e097ca218101531cd3ac2d735e41007ff73900d1709b66fdf9a0038c15d01c727744661240cd5088f6a6a22ee9e80700ff623348238dc0090a5eb4e6c202012228050ff027e0df93bb7f954855001eb08febfa28c771f0ffea93d5f9de61f07b134025ed617d630ef6887e024b31c48c2f8cb78ce38b154032556ea971c7121c77af6e2339097b574e70c0365b15d8fbd757b77a040ea80505b04e1e5e2acb967ff13688e9b09a63d2481c55a5fb940e91eb024500fa28a5a968c5e85d523808668bf0fe58ab9800327fff9c7af30e2c5b9b9572fe96065df3362557a75ef33924029039167e872d9b5098e018e0be833ba03acd051402938f517b2b3ec5920808e341b1ff41f5913d012dc51ff7a590d9ca363819aa8c18c065cccc08002f7fff77e7115a7ec464a22208197979b95e4ccaedcb91c0ccf68ec8f3628c6ac8996000d3e223d5c79ad73f02000b5fffd07008cde465d42f608765817aa04121aeef3097ac50218d0efa19a4f9e462180100e9baad49452122c503cad3ef8871f7852f52381a439119c60aa6adbd013024e216d3385c96579204bc4f5ce88020cb6f4ec63262dce680d5ba181f686ff14feac3230fe562b59bfee4bd7426087012a58d28da6b82dd99f46b3434902746d2f78a15a61f40015bfff963118d8a564c13a3d3c4b029d665902fa58c7391a6581f5a185c0fd28cf7df54903f34e2330e3441959e09207d074c4517808736b91402e9810bc5115a137f98e05aff75032db4e4be7040e733db4cfe249d1c8071652522a727a1fa10c0f118771fa0029e847e0659446f8dd56b6efe3b240c2fe986344803c477e079c26cbdd799347c5114020dc238b7ae1f21c8006046cdabee6d4fbfc500ff6611476b76ecdd80f94c28cd69ce798ec03f139495a61c630760400153fff7e0014a6fa114bccbaf1403840e0af14b1b5fa548e008e1611e39bddd90bf02000a1fffb19bd012ccf62162c288a0112667f0f54f5b0d4a7240e4b9594a740348334c8e044fd7198fca70b575bc700c167f7274b3310d422380f3c380e27801bc621c50345f7159710d28d62a1804d0184c71707a5464103744345864c63cff0d2381dad04da2bd1fda2ec0800277fffb800037fffa80007800058000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 27195434764) (instOfNatNat (nat_lit 27195434764))) (@OfNat.ofNat Nat (nat_lit 27210217352) (instOfNatNat (nat_lit 27210217352))) (@OfNat.ofNat Nat (nat_lit 80654748423224437385482758925351063299622180925048086077643004485626780456971161721020575095624722643674292638247024942759595840921438728484256164402014294694566057740298902063352828939919656114216362897111510355078571758934440153391825163304855369147017929145727861613908904958512955333167404147339916549956053517850930553588950295005862441407712699674420393242252606275150447777096522333190280463309686866483499716233761379874883849461753987921430685762152183954155554902686189354732723382640907400355121160779128149751916345690720159845896596467086008910821836607507227671589639069646262871616532020477476103962283326932240018674940469349287059430250795300805090558999701607871170592261573789643902112511068775374603064197115821374062008657614296488970072585081911359181309632790191888520067733320459010074139065898783774812845076990693869320297233387358283969550441727877244262760237751153952235537162819237196357266650488620190308691393528583150877088068291330866632143504072082445626115347536583690602806195571533278852011435551186382454208616079171081948798974150684413990939046177806385402816696844725934078896103137998273433603653683735423193326125726380624401120582653311795497128814647316539872691571858624774384406337080400807095718064153729409584965102879495505097496135291064579901567225390585140768163562548658093322631573275212759010497900398753330745463499525603514330082177223212805250955067788859182560047926753053013697265729198712736657928080286663189088551963134989976176240252962453213599855515456185516894021677192408096134597823419888308480708168259702396220634582042396360321562112933365764185299000796136304446115509829822077832818860321248540317118136274763290234137462566492191661123451152139206068716432267589102995536566478394816885192300160208946764578541241603955165815480749738543097774958871678864713212932371487031905184712862796932707351738139073422788825405383879440012600122035824887670024945429088050066808575852585812667360664360259461040532421336079620734460034316727702780611695811531571145837525770721054247101997441903820236206914176850811442289560473102541580080835497324836765496956780313154643596893520932157866801936805623910991026457063508592974006153552667116088658288147654565538044323511687071977939208812096922340435708623520710260574516674566) (instOfNatNat (nat_lit 80654748423224437385482758925351063299622180925048086077643004485626780456971161721020575095624722643674292638247024942759595840921438728484256164402014294694566057740298902063352828939919656114216362897111510355078571758934440153391825163304855369147017929145727861613908904958512955333167404147339916549956053517850930553588950295005862441407712699674420393242252606275150447777096522333190280463309686866483499716233761379874883849461753987921430685762152183954155554902686189354732723382640907400355121160779128149751916345690720159845896596467086008910821836607507227671589639069646262871616532020477476103962283326932240018674940469349287059430250795300805090558999701607871170592261573789643902112511068775374603064197115821374062008657614296488970072585081911359181309632790191888520067733320459010074139065898783774812845076990693869320297233387358283969550441727877244262760237751153952235537162819237196357266650488620190308691393528583150877088068291330866632143504072082445626115347536583690602806195571533278852011435551186382454208616079171081948798974150684413990939046177806385402816696844725934078896103137998273433603653683735423193326125726380624401120582653311795497128814647316539872691571858624774384406337080400807095718064153729409584965102879495505097496135291064579901567225390585140768163562548658093322631573275212759010497900398753330745463499525603514330082177223212805250955067788859182560047926753053013697265729198712736657928080286663189088551963134989976176240252962453213599855515456185516894021677192408096134597823419888308480708168259702396220634582042396360321562112933365764185299000796136304446115509829822077832818860321248540317118136274763290234137462566492191661123451152139206068716432267589102995536566478394816885192300160208946764578541241603955165815480749738543097774958871678864713212932371487031905184712862796932707351738139073422788825405383879440012600122035824887670024945429088050066808575852585812667360664360259461040532421336079620734460034316727702780611695811531571145837525770721054247101997441903820236206914176850811442289560473102541580080835497324836765496956780313154643596893520932157866801936805623910991026457063508592974006153552667116088658288147654565538044323511687071977939208812096922340435708623520710260574516674566)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece577_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece577_q852_oai
