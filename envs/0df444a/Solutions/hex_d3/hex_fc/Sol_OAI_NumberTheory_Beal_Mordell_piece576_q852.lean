-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece576_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:45:12.845478+00:00
-- url     : https://prove2.me/submissions/5b45e184-70cf-4ca6-9273-9b193ad0deba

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
private theorem piece576_q852_oai : Chunk 27178677457 27195434764 :=
  certify 0xe29efb871eb935b4f40322d858a0dc0bacaf224806cdf451331ecacc0d0606830149a69dfe239e8547a020a638d9cf68e1773f03b4d2e163d361ce5f1425802b41c8431e87eb570b1cd014d91c9b270db18fb1c9203fffe3fff57888746960bd151d676cb00e184284f02c310645192018c6c59e70211ceb54c700cf0711ef1216d6ade18122b0b06bdc07e984fc0c756eb873a452a0c7e0671f15cc6d352b2f9a373401a2689071ad129cb7e072f47974a0ff7e8ef403cbb1c68e3e461e59860400133fff3c7a91578c70a78565ae4b03b7406c76d8ff4cd8618045de3e2e3ad4e83fc492c0ec2b9ca910001dd1e0810004afffcb2d10b562f0a2e1a3df1c015dc4bd6ede5ac4ef628079b5d8d607b77770c1008779591757316a4de4e581afc3a462996ff09250c03afab91045c3fbf6a62807b75e3a8413c91727f1c0309ba93714e7d74e9b8e01dc8ae8c316899b17dc70200095fff88ca51849654967e143d658181835c0b51607f4341032477730e831ebf4e08a01f6f7ed0bdf45b276c4703030db56fd3f3550806381e91c83b74a6f4ddd645034bd0df5f73c12b07a0221c9ec4e9bef2465040d562d3e1b4827b3b2080f2b8273fb88e29c3d01252e6aafceab59b108a0473edf63f72750a0f408c573b1a3b3154540c8e046d0a57ff9a2bd59d4303bdf9630ccb3564b96a38043ec22e12f56188c991c0800257ffe0f286a99b018209fb7e00a9109263be18922dec70200095fff7772c6dbe4f73d0df982380244b0511aa25bc27151c0c8705d58b07035e9d48e05d45034248a7832b2314021ef1864c1ce6fc488607b29fa4a5e0f845f6c301ebcbab7ee4a70986c8a01e4ffda8b855637331140c8af33ba56776a61e819ba0d7ca11337800bc4900e3f83dfeb92e6c7201c99035448a9cd95dbb2404668b25c787495d2222806d7465fa4bc79fc9d512c0bfc4f4314d03f5c37f248194054047788b686e410114b2457c3a207e509b6581abf3f1cdf9388b5f8412c0800257ffda924a468b30bfaf5936281834d1305505b7211c1032c53a81c35c4d2dfe180448f634f5fa7e8de9c5032d4bad910ba31b1e239201fbc771785962f8c3fd2409a7a54cc8ecc58330fe96026d6285fb5b3ff9958ecb00de8577c54f714223863810004cfffb1104d25727d6cfbbf6c92c080027800147fffc7fff280007800058000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 27178677457) (instOfNatNat (nat_lit 27178677457))) (@OfNat.ofNat Nat (nat_lit 27195434764) (instOfNatNat (nat_lit 27195434764))) (@OfNat.ofNat Nat (nat_lit 707799634433547294428566848695870693422826849851044973597654335180969011352404701230644222038985333672130925438696986942028621049787948043532451730809825784089574950892365569645694517404907780408080973168762781321449466305837930934304032741743847068913030388670561756544932183969430370249817503097798083474567949238145896786051205736674260266887486576444234572737985459320477712532962971942750485284040144885811549325357400831894883086848289459855176752633186183896507291318345589292500995659327604766550429196431571018503380617710640860308774616764709107310730612232671193080403814996143429179212714257311840972904893587123291965576948066891121701737511123085207782571247660825650815727966197465373145933167673219532631874855414554797400751649199793462274839049825610035982969066768793058015373381294768625441158650156619674245903236781051792652361969562559255856043770454954108717346214322280097119523983783854743063378316390145217240090862883634884067424689629737726667535683290689646972161047285695541604955629969529916657311561701968030201724631892017181532299954574853170665040090393343359200229292280405944213253166063830871656266031125167797196306605628061086795910872374993424471842711006400075928700511128580665583225826835497930668159936207052911571824717459349499690847210074030351186699620598248008402937788266851719074386852723116495945814772149240876949523448638030701622903626463901695221075035899886836805895429579856589753311460909074909418553331028507761823944377086870463449220225390327603670795525088188881402404842776254636741850932038645039402439366303760603296676438952926660487660430739814207500837968183631143296872911396848314581469694796107580071084083261751189098229109733985493240130278982707319272373165546422645525867331893898095786207376872510301794092450779792033705720960053759842777075620049005030729024491575435245274360007765870299206243298525883997661106207885996251743946523279999905262071772575110581866474207757528997464319113073840846241975387562634759505373280814297121003928786289556305791307114731755848526863164240949543164182534) (instOfNatNat (nat_lit 707799634433547294428566848695870693422826849851044973597654335180969011352404701230644222038985333672130925438696986942028621049787948043532451730809825784089574950892365569645694517404907780408080973168762781321449466305837930934304032741743847068913030388670561756544932183969430370249817503097798083474567949238145896786051205736674260266887486576444234572737985459320477712532962971942750485284040144885811549325357400831894883086848289459855176752633186183896507291318345589292500995659327604766550429196431571018503380617710640860308774616764709107310730612232671193080403814996143429179212714257311840972904893587123291965576948066891121701737511123085207782571247660825650815727966197465373145933167673219532631874855414554797400751649199793462274839049825610035982969066768793058015373381294768625441158650156619674245903236781051792652361969562559255856043770454954108717346214322280097119523983783854743063378316390145217240090862883634884067424689629737726667535683290689646972161047285695541604955629969529916657311561701968030201724631892017181532299954574853170665040090393343359200229292280405944213253166063830871656266031125167797196306605628061086795910872374993424471842711006400075928700511128580665583225826835497930668159936207052911571824717459349499690847210074030351186699620598248008402937788266851719074386852723116495945814772149240876949523448638030701622903626463901695221075035899886836805895429579856589753311460909074909418553331028507761823944377086870463449220225390327603670795525088188881402404842776254636741850932038645039402439366303760603296676438952926660487660430739814207500837968183631143296872911396848314581469694796107580071084083261751189098229109733985493240130278982707319272373165546422645525867331893898095786207376872510301794092450779792033705720960053759842777075620049005030729024491575435245274360007765870299206243298525883997661106207885996251743946523279999905262071772575110581866474207757528997464319113073840846241975387562634759505373280814297121003928786289556305791307114731755848526863164240949543164182534)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece576_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece576_q852_oai
