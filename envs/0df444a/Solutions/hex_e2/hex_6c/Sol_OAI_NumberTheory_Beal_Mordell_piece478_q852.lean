-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece478_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:42:04.461385+00:00
-- url     : https://prove2.me/submissions/4299054d-c48a-46d5-bc94-635e7988f43d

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
private theorem piece478_q852_oai : Chunk 19404437892 19410472032 :=
  certify 0x12e356acc619ecb5c8180a14fe3a0f8c7e64d1c0270afbe55409bee760208fbb6f8bae847cf4012ef45fd6f0e7acddfaa6818161bcad8e98948b90c0cbb399e867e49b1dbe281d4eda6c9c78b462bd0113a31904e1a657d6dbdbe980a2a42357ab1d2cb7334844563f14792ae5969e0799df69c8319cb0d3f0129c8a7d20ca3d65c76a9a0278c1fcf4cacb35344be7dbdb986c325ca48186c806cce0a985f2981eddd69d84c84be74bb35287f3d40edda4a543a7c0ec7f88b4d64004dbc5e833b4987f91a9c9f609a56e5326d28c78f042f0345f063478455135ea14d22ed1aec6e874f00d64bf9ba18c1996f00030ffff19b2a1c395cee247bb692c031f12b7fbdb2b5f0e0815579bdfd7cb4398cf51c0f1eb8c69cf6293c5fe280148d54cd0e1b87c09c50241ca64098d2e4be1218068b00d7b329db5d8fc0c059031b631c893518999e068bf96b384f4fa5fb04030b70c684d4fcb792a1960098151b6e480855bb00feaec3cd85e39c07a16581180a04f31f07bb7bd006a6e4e97396d662fe039a0490ce601bb2c12844c30384651de819a16572018cdf183139ba8762cf240248b709331f9986c19d3945ab9578c538cc900ad380e960ef9ff048206d414fa64d2a4e2476521a3f0d52fa4520bb76b54d272521085a6f79699d84cd0005467505f6359a400223fffb04d317b4bf5dcc11343023add48a1c8f5daa358a07cdc358df58b6c4e40d5f2e265c27c00dfa08070f57f674b5afad4fc0e2c93d4b3070ae776068303418100086fffe73150b83d6d110e426a52c04f75d48ddc46f19e4824805aa2ca8474de0df6e45033c2570064586ba68ae3804cea36faa19a314efc0e8591ec0cb312073e2e4819b5e4e835c838bb9007fa7e5f57652ac79618064e2b45498f39e42e432c07886e3b7848d082a7e063f4f732fd2276754afcb038caceef071d514038207576a472d6b7bf0ebaa66751b48a727eb295420e3b509d695013141fdcfb718210a74c0cd11784353da5da7b00082fffe3d47f990af6f1a3211b4902769444be68ab61b61be58136da3360de6c7402d392c0bdc20ee198ef6912828e01dd75f0fe00d82c46b5cb031b7b2886be18b75282071be8a737df319f9614701c08d88a932a73e995892049a96b2b39fef92bd5140d95c1468e49ae4ba68606e6b1a61ecb34713fb140edb7a6f5f71e0a6e0601e3a530880a75f3b140152fed3b4db30989e80784fac6f9ca96d7050c02cd45a033f1b2e75e81b1625f1f77ff201b7f4901351b5d961dedaf79f807b9fea943d406b3903555d1dee3096295d81c733af08388cab4ec055e83bc1e8048efc45d3856c81ccb6e190d52bb7b8fb85ef1d43615c1e7b7a920338cc52f5c035213b034181a0c0853c0cbf9f0113961d296066d8155107c56333d11c6fd614cf81778638622944d4a6cf30ff3f0bd90333d07ad5c00a849439384079a7b0da1064b471409940f94d028efc58668c3cd19b6180fc990dafbf3bd74ec0de4c1d0de5eece3407453aa1d33967045acc7b82fa3986b54157264b2658b5e9888a7819e0a9172c3b1cf38f9706788afc4bb57c198a07bf9ad515dbce4e3f9de31d66335ecb38dcb901e7f68b548da836a392764407b2ecd35c03c6893c8df3817b75f2b930c53f9116445f51408003f7fff1800007fffa80005800038000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 19404437892) (instOfNatNat (nat_lit 19404437892))) (@OfNat.ofNat Nat (nat_lit 19410472032) (instOfNatNat (nat_lit 19410472032))) (@OfNat.ofNat Nat (nat_lit 39172850633745781369232745895082070981929858686658018249742726779552904587628751824403930668069330451072473561996806164113789113469741987295421338358691253066132558708505328186151348625215345807440727286884857219961884645019942835810898871757668295574286352903911551440131659027183041213835864752967357901497294172359519591403156737955352541896158279411040819288129632992623662393696803590520579383670005939740006413505488564397118434158131006917549089977883464324670508366813114992022716528827657904736489915837419453639155806541886327050365559220350996250027924706001465474809456728467548582875470063661574576545863397298651567685346543424524934653262214266722570408270422951843214523635751907763993237071588387801592043803331714144727564213465357400350007044544346593859883099410778113278613515457084227100257947343988220175255511598548188705887394862431743660472423193765866799234033421090583923793879253559786989786294231514938701914118240934524967768850860893524268050996478591155820947833858924501377574980488301061184074021988187958088586494626378463780083620865784029000816346142919621004771553468563918765726071350021822515188311853061615008408288476131858547643811869684441739954706111598042253245438695077131054787195004738790207171625161422958328179277858721594869183083677950156171960993924880496371562209289617185611036004560285357464336749721723999263280384714519801311820847550689963468842156925322287333568471896183280410735499375161821348534743630722926816193069647892655429266155957413482562096533191289769289238844844032164156602301223006793262996344977203797733709005611640647222407585512152547997764176616955749814544218222162008694679476964994856977756677750876120301338786502435958018249903866106856381787466765121536200261383071243370954208365207975052129363821236631493561423338075606305211809725026731281174191850813460371944260623644238465426994453616524273449802478959752949169507735921220416568233409347234245757842478310049659860408717693473960703858932985577523298331915750577837308512908242181590645250590041972512760653005643307591170616614788697971663662584230850875807090772663307461627072558051755113117380773765330935171855933963914578366940368737673777018043756599528029741547480299720212704751016818909905545992802805201438512181023029669084588382203371059734076647516998515704269081888988300184580933762800109911932366029731153964439426904969417335898735200607373740037504201971300395154286308709988681512680782424987575962425685919511795297414992740068673723845451070895580000401709500574341406560106496345479455084055440184947732704045111295508869052729495293096336294172392225768424576862419917733163906954555825824144693054531499342402338906831972559390794570392820062465871029459132445741424664594420889059744912859916737952215124247363636637177943155795592081452492438523921412548102196352395814887829344931729622543043031447754701575780676274072584196) (instOfNatNat (nat_lit 39172850633745781369232745895082070981929858686658018249742726779552904587628751824403930668069330451072473561996806164113789113469741987295421338358691253066132558708505328186151348625215345807440727286884857219961884645019942835810898871757668295574286352903911551440131659027183041213835864752967357901497294172359519591403156737955352541896158279411040819288129632992623662393696803590520579383670005939740006413505488564397118434158131006917549089977883464324670508366813114992022716528827657904736489915837419453639155806541886327050365559220350996250027924706001465474809456728467548582875470063661574576545863397298651567685346543424524934653262214266722570408270422951843214523635751907763993237071588387801592043803331714144727564213465357400350007044544346593859883099410778113278613515457084227100257947343988220175255511598548188705887394862431743660472423193765866799234033421090583923793879253559786989786294231514938701914118240934524967768850860893524268050996478591155820947833858924501377574980488301061184074021988187958088586494626378463780083620865784029000816346142919621004771553468563918765726071350021822515188311853061615008408288476131858547643811869684441739954706111598042253245438695077131054787195004738790207171625161422958328179277858721594869183083677950156171960993924880496371562209289617185611036004560285357464336749721723999263280384714519801311820847550689963468842156925322287333568471896183280410735499375161821348534743630722926816193069647892655429266155957413482562096533191289769289238844844032164156602301223006793262996344977203797733709005611640647222407585512152547997764176616955749814544218222162008694679476964994856977756677750876120301338786502435958018249903866106856381787466765121536200261383071243370954208365207975052129363821236631493561423338075606305211809725026731281174191850813460371944260623644238465426994453616524273449802478959752949169507735921220416568233409347234245757842478310049659860408717693473960703858932985577523298331915750577837308512908242181590645250590041972512760653005643307591170616614788697971663662584230850875807090772663307461627072558051755113117380773765330935171855933963914578366940368737673777018043756599528029741547480299720212704751016818909905545992802805201438512181023029669084588382203371059734076647516998515704269081888988300184580933762800109911932366029731153964439426904969417335898735200607373740037504201971300395154286308709988681512680782424987575962425685919511795297414992740068673723845451070895580000401709500574341406560106496345479455084055440184947732704045111295508869052729495293096336294172392225768424576862419917733163906954555825824144693054531499342402338906831972559390794570392820062465871029459132445741424664594420889059744912859916737952215124247363636637177943155795592081452492438523921412548102196352395814887829344931729622543043031447754701575780676274072584196)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece478_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece478_q852_oai
