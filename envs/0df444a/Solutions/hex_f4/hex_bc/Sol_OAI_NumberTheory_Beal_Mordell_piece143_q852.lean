-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece143_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:35.517766+00:00
-- url     : https://prove2.me/submissions/69fab05d-1926-4a39-86e3-fa6581cdc18c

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
private theorem piece143_q852_oai : Chunk 3811932328 3812235432 :=
  certify 0xc168f5e13ddb8442b51409fc856f7594beaf6c78e02c86e2a0b870a968b040acf1885bf86b0df7ba28189dc6d68b8c3dd4ec0800107ffff6b7527aeeb464abf7aca6814109e9dbd6333e989a34d02345869273992221a12a580f434b0a8948d5a998272c0887a91455f142476307e6811c124559ae3cd09cfeb2c0c9398bb9d97b7613898e0426cd9fce59d160b17c70319621bf4c9763f73be381197ccf215b62c56b98c9021fc07c963bfeceb11638060745178c820cc1230c0734a5b0f4ba45a41e80f6ac9ff5f086acd87c502ac19c6e4f59c0492e1807307fd2a0e8df968fc095a0e42a64ca9d190c599e06f72793be52a9f01bf004be5389c2a78af0ed6380dd7392f7a712fb66fc08c487921f6d1db4ad2396057aaf02bb69ba558f40ba2b10231e7e237aee2815297bd16d39a7f6bd02ffaa14bdcd2fe95d80cf0537776cec97cdb62c15d90215ff2b88ce4577c94924d6b093d64f54dc90297349cd325b4c477820327eebce6b6dc17d4d4a57540920f1313c3ddfda798be03b381e6d575bb7b2c0a8adb7e7d2380447603668896c1139ac89413105540df09ab510bd478cbaa7fe88f4c87a8a09cd037c26ad442f51c65abdfb664e4bccbfc8b4f0282cf6cdfe55499c8a8a04e721ece26f29181b5b09623765cf8e45f17dd8a5026e9baf7323046e5b20da40999230f5408fd320e7b9d7d9f75fd106563f217ab7bcfab065556b496a89c82186c7ae7332edff72d3e745491326cf031d61575a465f61b1c66c6ec93e9dc433f02ead43de10c96b31182055211dc183e3e9ea40e135da58e1b6f1e3e0eb4aa7db6302ca47a0b4fba81cd4f93d7036a8b65a3f261d97931dd040ee7562aecd79b3c0a7299aaceff84d6008604b5fd3d522d101da586cbffdb9770da6576e6ec01784df54d5240bde1314b06134b2575c0aa6281848ba83adc7b2dc6988839a651845c5026661e7846272ddd9b4b1fdb3237746aeaa8fca1f1dad61b1a832009ff229dfb1de7fc6b80564dfb58f078aadbed400377633ccbd061628031b9613badc0d2dc00ae277dee4a2c73b2a2818e27b0946c9ff46ec0dc2646fbde733e595e2817502d69e26aad017a86b553feedc6b40e3811c79995f0572438bd00bc95f4a0fce093e188a040b42862a791dfdef40f4b4baf3bbabe9a5608e0304d7fdfa26184caf4080197800057fff27ffef800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3811932328) (instOfNatNat (nat_lit 3811932328))) (@OfNat.ofNat Nat (nat_lit 3812235432) (instOfNatNat (nat_lit 3812235432))) (@OfNat.ofNat Nat (nat_lit 170031291823120720181786757736704547751891824271661114285362296956281452712851730809012910752168751678439600314700947314019978644896787266359313459259373664167935708682539324660703905010011235690369529118781813146763795389860790076763285155260267182169190988347864129403896759540975917351877091706220583059794983845931077372441328418719044406538160919665183970276464372398989582063400366041809199546975394787186721543494446382961879910356977988497120860421570231981558216685688210117480325756159236186391136118889793753897581198084017979447397539558876632162865575663291342754737115625358396798858768120718659054454388602642565283804034888267601075068576017486092036528222666930406538828568688879547321349461616282973268906352667882687692544863076442827816855894474241372489860727004616583540671845507558966108581407091610115387691402988177693183713766582766548624600292696589701329346146949597548081311404422498445462676025701387073782004820704817920937533848865089603191857030759062990743640947876024627861790408304167354660546119694980826848060237993456737411163053803271313048118687883937036866150565878171593967238296397956331949763782724063371966560719396779173268453890467776687834921009195104051050087623404147419483980178615483420308501848386808756432313184890302534916332420837720353850092523636343691452139641872410793405266520194821075905526845824132042429986959993500408286682565806031757861238728038861994506532821835930645161070832309525263341745336005988659765873649277837553553875058556071697169014541463708237694772308537403609429680843551675553618570036080199341638463893600746993237476139476055874867424032522237728942163544292633845901190590696456320575439998393763148993889255133632522200260962736375428152063174252430991533111408150240986484447171545171448402185068169451447305797769078258828309407230696224362649717902804499240242968679305129541713937519365168592625757261928278632326743898902647356087200091141083219761849530198680179866506547916825323870342384190396544380393088748112341516201922747851229688865756806631050729369050879385143550902295662217155575808) (instOfNatNat (nat_lit 170031291823120720181786757736704547751891824271661114285362296956281452712851730809012910752168751678439600314700947314019978644896787266359313459259373664167935708682539324660703905010011235690369529118781813146763795389860790076763285155260267182169190988347864129403896759540975917351877091706220583059794983845931077372441328418719044406538160919665183970276464372398989582063400366041809199546975394787186721543494446382961879910356977988497120860421570231981558216685688210117480325756159236186391136118889793753897581198084017979447397539558876632162865575663291342754737115625358396798858768120718659054454388602642565283804034888267601075068576017486092036528222666930406538828568688879547321349461616282973268906352667882687692544863076442827816855894474241372489860727004616583540671845507558966108581407091610115387691402988177693183713766582766548624600292696589701329346146949597548081311404422498445462676025701387073782004820704817920937533848865089603191857030759062990743640947876024627861790408304167354660546119694980826848060237993456737411163053803271313048118687883937036866150565878171593967238296397956331949763782724063371966560719396779173268453890467776687834921009195104051050087623404147419483980178615483420308501848386808756432313184890302534916332420837720353850092523636343691452139641872410793405266520194821075905526845824132042429986959993500408286682565806031757861238728038861994506532821835930645161070832309525263341745336005988659765873649277837553553875058556071697169014541463708237694772308537403609429680843551675553618570036080199341638463893600746993237476139476055874867424032522237728942163544292633845901190590696456320575439998393763148993889255133632522200260962736375428152063174252430991533111408150240986484447171545171448402185068169451447305797769078258828309407230696224362649717902804499240242968679305129541713937519365168592625757261928278632326743898902647356087200091141083219761849530198680179866506547916825323870342384190396544380393088748112341516201922747851229688865756806631050729369050879385143550902295662217155575808)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece143_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece143_q852_oai
