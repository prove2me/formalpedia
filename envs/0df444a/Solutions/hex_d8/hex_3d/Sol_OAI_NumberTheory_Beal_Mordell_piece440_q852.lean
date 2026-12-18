-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece440_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:40:31.615688+00:00
-- url     : https://prove2.me/submissions/08f39d19-3335-4d94-a10d-aafa5969dcd6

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
private theorem piece440_q852_oai : Chunk 18795766696 18804738836 :=
  certify 0x600011ffffd1e6509c4ca4e169b5f6581a7f1ab152c2084182d1c0c2ce9a3a2b67a373bca480cf7246845aa7821dda4900c0310db7953ab932820321052b33c2c0589e5140a3fb260594e5a48f7e05223452334d1acac74302cfa2f8cc844bc313e719a01de7cb356086e786f40c11a0b516199188a7e03309921da005753703be49ec5660bf77e758a0153588777d3ed90cbbc9795404c5cfb963d2d5df7ab0c651f5d38f8da987340d210a1bf30bcf6cea228732cf75c758e7289922587de6ea3c88b6115f5bbd476852681cddddbcb01e92cbdf18b28a9c4cbea54e860703c944bbbd0e6e890a621d3a07fa6f2eba09b29d1ad340786c1b8af5565dec918a1bbc8bcf9b53f03684c1019f65b7f87a02bbe2eca2a99b78bb040a2283a9e5b9d6307601ea0253a2cead7b3b0200145ffffe0014dffffee963f72d6eeaac067a3802945aca600ae8babdc502a1572e17924449378201c33c7fbda28f73703950bc18e5cb45f1696f8eebf568244a30abd764e792daa499bea32e0cce34348a626ac81f10e2223718a8faebf2be9ee274b3217872860382aa48d59af36b7023c8d42ee20be9329f81000a8ffffe3d42b0b17330662ed04902709c0bb7224779d9f806833c7f62d330ed0c103a0326cb4d0a67257399206589297dd15f7ac2d040ca9759af996a7429a18e045de7edfd9830ba837140c43a73e03092d7860fae680e0bcb23afb9142390370b251029f7cd2cd8201ad52ea6f8c21a1fd040800567ffffe20a1790ba260f24c7a4804ac6bc5459968aa634502a62bbf9971f221f94f920424092576f5a74a65552406b7b04f63c1c1c7f68a481b5d18be6b68d42a30c503e4cc8a56c288ca76820691583fe30deef063040b10d983def979ba36081c1c48a524fb1cb8cd4500be69e8f6ec90416a820692bda7477e34f077040fbcc692f8427252e7e05b3be8de720dd94e40a5d22b8bca9a20de318e068300d64ed1e09744fd7201dff2d6dca35ef8e6694b0306b5175c08b9babad765801b24e9d9edba084bd03ebe9eaef908f269e8206542c6dd705e93f07040cc88826817a45b9c80f7872e78187a8139035ec4794b96f0753fa181221e7d57dda0fa6250c01fee6ffa4f893d078860649a1f0599feedcb3f02391cf74f486b4f09f81000b0ffffffbae30f24cdd91b1fac9030fbdaa0ecf7b2563e8a063bfc6565eb48c9150408005b800357fff97fff1800017ffff8000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 18795766696) (instOfNatNat (nat_lit 18795766696))) (@OfNat.ofNat Nat (nat_lit 18804738836) (instOfNatNat (nat_lit 18804738836))) (@OfNat.ofNat Nat (nat_lit 7351937582143676323839478770792588132743446351513047708394124054911800615831425974208546037247917388373032841473078317952106412006351353447357942233463799306543012326003280787287588823015476631895193058401286809399090301603832280055699070561579611255663670679811286651971890585943211762612816783933604745443926052890269458887071518734793815465737878815442032784099466556931610877362892656562744904421296047646264314452024641267766694989554506498469114431363842567690025504582478244490112991722312513530679008960466821880906768514248901309366591798010281775316783421350864583611141441563421422373428944134828106143272293495543511298732064030150961439573367153821664418106140602206643539676580288024798765064589673994244419580638979454326770941148002829110951447563368131749843686648856027584464083521151332279921557011456286927639438492712847805032169273918527824820423995552025225286866942169591916122292308581299951571530405320260003106406328451754330726450575594746995379848769024677681592250838485621830846416454710946877084957223365612049913169224931080008829276397857186780365978536705296903709064943724819804938750480101244496246731155709535370620539759103734060569600009121367054701065623797104675620947045604562666474055488802770659835134509623674905778021755076286357870656887459244306024582561567899964000551451539028114137989161269955568524360663504974920381037510831678562936613900382155634641518523764342875641177147275661701557245216746227696086342553510812294283107123942758780655094825621043321532982107128843107675453302241829395761822428517547461439818387752978987370290893251731009100813149048736886817122837114099313951238893908063518523765764766405051592650101260019800139928406842679228415909256746183718269759314080108115599517507144993487742998570479921546843560332572273382917424631411356291868359492985964176573101616214033104785097730729551230640875805512199871218301665297894725264524156817330721787866583788319309353540016601258307167859669349474034892452916927772377617851457999012360640761258624023902515841581696032307792248010264675269950085751620834771912248765645942707058373539422908372170047492) (instOfNatNat (nat_lit 7351937582143676323839478770792588132743446351513047708394124054911800615831425974208546037247917388373032841473078317952106412006351353447357942233463799306543012326003280787287588823015476631895193058401286809399090301603832280055699070561579611255663670679811286651971890585943211762612816783933604745443926052890269458887071518734793815465737878815442032784099466556931610877362892656562744904421296047646264314452024641267766694989554506498469114431363842567690025504582478244490112991722312513530679008960466821880906768514248901309366591798010281775316783421350864583611141441563421422373428944134828106143272293495543511298732064030150961439573367153821664418106140602206643539676580288024798765064589673994244419580638979454326770941148002829110951447563368131749843686648856027584464083521151332279921557011456286927639438492712847805032169273918527824820423995552025225286866942169591916122292308581299951571530405320260003106406328451754330726450575594746995379848769024677681592250838485621830846416454710946877084957223365612049913169224931080008829276397857186780365978536705296903709064943724819804938750480101244496246731155709535370620539759103734060569600009121367054701065623797104675620947045604562666474055488802770659835134509623674905778021755076286357870656887459244306024582561567899964000551451539028114137989161269955568524360663504974920381037510831678562936613900382155634641518523764342875641177147275661701557245216746227696086342553510812294283107123942758780655094825621043321532982107128843107675453302241829395761822428517547461439818387752978987370290893251731009100813149048736886817122837114099313951238893908063518523765764766405051592650101260019800139928406842679228415909256746183718269759314080108115599517507144993487742998570479921546843560332572273382917424631411356291868359492985964176573101616214033104785097730729551230640875805512199871218301665297894725264524156817330721787866583788319309353540016601258307167859669349474034892452916927772377617851457999012360640761258624023902515841581696032307792248010264675269950085751620834771912248765645942707058373539422908372170047492)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece440_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece440_q852_oai
