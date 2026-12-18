-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece861_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:55:12.580043+00:00
-- url     : https://prove2.me/submissions/d78f3e96-8741-4969-b966-d8253e0e8a51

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
private theorem piece861_q852_oai : Chunk 69667445328 69808795889 :=
  certify 0x3000390000cc0c0e803cc8af3a46661f18e00751118730bf0bbf851408001a800048001880001be3dd7268376f1d57e0065c9d2d24e0dbaf0f140219b21e7a0bd899c038e06ead8a2487c5ab6a7040800167ffff800137fffc800117fffa800107fff7b869954d2fb41d0c3b8e0400073fffac0006bfff9195e1a4fae066efe95acb020002dfffc200029fffb60003200002000b600093626ba0d723bf206f0492055ce6bdce63cd02ebfc7038464a70444fe91b9d39202535d7015b15fe8a6f54b02000be0008b0a2793139805000b22a9a02963a70d0cb01b9e1cc703285fc0025322e67f8de5802f97b6ab48f4d8074a72c0e29e8e88b11f0424ff8e040018400100add2a7c53cce6611ac70349c40a863b22dc49f803751fa35539f865841006eef31c2f54b4807c46580b459bfcc1b2a5ba3f1c9009b744f211dc6081e61810005f0003b9827902bd558f5e1c7c902daf26d1969644a00de3800908f5e5efbbe9e92b1c0521f69a7ed3deae28f648019e569c9221f6c2ec02effbe919afb302ec5648171a9dba1c7254536fc008c5c28db25f850be080698ec9c211b1b2e86f1c08002e8001b383e972a512d3d7441b9601bd5dbdf1f0c37b265b4b0103d59f7faadb44947e3802b460ffcd2e9afe1c10236f82e133cd8232882015cd4f8498cff9964f14017347f35d69220cec18e040016c000ca6ffec4e9eca756621b240d39f130acc11ed1997a4800e89d09aaad446a87f1c0967bcf2aaf93dbc6578e022426cf546da2c408002b800163cf7d30bf6ae8159fd02680614d8fd3b9a421ebe5d2c08a8ea474e8be905cf86062979975eeb6c82470408002a80014c1553bda7954f79203e4800f057e76b26c7db015c90046bfd8aed166cd41d8a03244d841776702610a724005d59acc3c0f0af672e4814293988c66db2ee26c503ee65d71cb97bb06868a0612e27eb15ab24e1b71403c483da7f215bae3a0648010016991ff89d0cb4100c798306022d995f3d8a01a9780c1765dfe1f811408002880012223d2ac079d1500d132480ab2fa8a6a9616a16cc500c092ba4350cbb14b2a3810004b0001e7bbc525db445ca6f1514d021390938a32728ae56d920221c7db79d120149cfecb0377721232b9cd4c86b8a024b1c942ece10a43a04702dd11f3bdeee428476180570424b6a7bf733830c0800238000ddd51840a92b4b0fb6080467e9ee646559bfffc500e97ef6e0466182de61810004300017c842279942f333a60c5002160b46af053088086380498d50941813f0224cc90375348a7ec177becd4e38042e5152a7a5d3cf2f71c08001f80019800188000a800108000d8001380011 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 69667445328) (instOfNatNat (nat_lit 69667445328))) (@OfNat.ofNat Nat (nat_lit 69808795889) (instOfNatNat (nat_lit 69808795889))) (@OfNat.ofNat Nat (nat_lit 255914996825098496939735737924929566310021018322073058220952080677072855733004464165307808334433600988858669323238881421726437583660780269711472502300921644685587967681542949941093151936616759170421008729516092048683413564033903829926089568089576206671577380317877609643955781460909253932891575102177021720969560155136324415738187705225289618321753756150680036803659241661899758195893371036683610741403560177722697457003535991399088548718281432786121890989016210462421473782484596735213631154756774243955361641750173958854016165913901022998399521337173588641895566014403086262127775693246822806720798293505505374440546858312618887875767465609781539578104303614697441582758546839623027867393412222732793094487836050449930710164743669916945934509150309555508610940528476116693288309058681053790708137882298546000545630916700191917661925214695186926339620945455268638049803015764030128363663702845204816375488929853726501366545057268862240549580061106325392490980805721624170357248413427848174443267295141949850920911088934030317017373159588649714706138308162074253850722178076347718700885899197235962028348232645301506979428698633482035969867609628924735351682018914247700308465940084734712300184585138053882710348435932009789671453163906647319922087682392128539095418949829605936299802168723349086174653391292416081310004873601905923361816007795552838720450450344227364652351093612432960059648509605523157760683131693587132924590140770806523440253251685181627248650920976151815772209119088311046850749158350768766868599564147900295895842461455779243590141872449174554936493475273683329803109532586739095643870565587156878937282106230272917366428785894756504991067578069277624171879263358367269756906707943168377196380127029304161522393206078613214626260613776365094554187706106190966616494260523758243593792050223763909604148994526482487435814501110965491000746525398471104161334051835037284245314429440184464085400540838209882347420092796740929075336051747882085504919424950725858703253888663232257490722772922454697774853856672530382815490088567278064878860576322455381065791880177626841745688224445793668151552445969624722214508709252614375102540062421364887124614002436233397718534926332047936712297685649010741635974468691811766233866733848194467876585662310327946209352807136221889829514998785611258161143127474193) (instOfNatNat (nat_lit 255914996825098496939735737924929566310021018322073058220952080677072855733004464165307808334433600988858669323238881421726437583660780269711472502300921644685587967681542949941093151936616759170421008729516092048683413564033903829926089568089576206671577380317877609643955781460909253932891575102177021720969560155136324415738187705225289618321753756150680036803659241661899758195893371036683610741403560177722697457003535991399088548718281432786121890989016210462421473782484596735213631154756774243955361641750173958854016165913901022998399521337173588641895566014403086262127775693246822806720798293505505374440546858312618887875767465609781539578104303614697441582758546839623027867393412222732793094487836050449930710164743669916945934509150309555508610940528476116693288309058681053790708137882298546000545630916700191917661925214695186926339620945455268638049803015764030128363663702845204816375488929853726501366545057268862240549580061106325392490980805721624170357248413427848174443267295141949850920911088934030317017373159588649714706138308162074253850722178076347718700885899197235962028348232645301506979428698633482035969867609628924735351682018914247700308465940084734712300184585138053882710348435932009789671453163906647319922087682392128539095418949829605936299802168723349086174653391292416081310004873601905923361816007795552838720450450344227364652351093612432960059648509605523157760683131693587132924590140770806523440253251685181627248650920976151815772209119088311046850749158350768766868599564147900295895842461455779243590141872449174554936493475273683329803109532586739095643870565587156878937282106230272917366428785894756504991067578069277624171879263358367269756906707943168377196380127029304161522393206078613214626260613776365094554187706106190966616494260523758243593792050223763909604148994526482487435814501110965491000746525398471104161334051835037284245314429440184464085400540838209882347420092796740929075336051747882085504919424950725858703253888663232257490722772922454697774853856672530382815490088567278064878860576322455381065791880177626841745688224445793668151552445969624722214508709252614375102540062421364887124614002436233397718534926332047936712297685649010741635974468691811766233866733848194467876585662310327946209352807136221889829514998785611258161143127474193)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece861_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece861_q852_oai
