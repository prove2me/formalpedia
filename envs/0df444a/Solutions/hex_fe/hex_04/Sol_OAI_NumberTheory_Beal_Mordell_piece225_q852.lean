-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece225_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:36.395608+00:00
-- url     : https://prove2.me/submissions/44ba8d74-1690-42c4-bb18-db578ccf6a68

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
private theorem piece225_q852_oai : Chunk 7558932256 7558972716 :=
  certify 0x3da37c5006c8a2534c732c0c38f5f4756693fc64ac9603ec78f37b066c148f40d10e29c86a07eca7429960734735807707472274d2408fe2291bba5a6e99e804e4778359d25b3301b1c030269b24b56061076048715ce3b72ef9a0f40b1e8b88f8b597cb9e81a7896feb8937288bd02c57621a236a2d89f84920324b54c034593bd934302d2d83ae7b078d77e0a92013e80e7e4d968cce40e352ca8d3656de38222813da717fbbccc52b9014a87a005babdd525195532b20657aea0f0ccfc333afd4eeb6c94e9bd1139fb9281b200f935a8fbb83bd36fd977088308af12330360934b2052fe772c86466c3e2ef935deecf4fd6e0533a210b3a4e75225514055b83129143ba28923b83aa8193b2ee3454145538f1ffaecdd18afb640628658159d7fe18e11c7fcafc5038a10f1ea37ffe11d0425819af807b4248480dc066f2ad923e60a5dc06f70a6058ac699717c6b60e3ba349e850db83ca1753349e04d649afc31622975d4303345a5c6c85f0f390a1920334322f9c3c842dd3ae7c3540b638137836b8916dd1b3d31a7e44c85337692405cad9fad97b6df46776092a81c1c17d8698c230f322d741e82db3720c38a02e36e5ef0e2dfe83aceab4409ade0b347368b5a716b4ba966c9443db7d0c0ba55da3dcf37189c81773cfb315c4040aaf0c053eda6f0562e336c288b93ae0665820d589ca0faef3f61f1f3f50f26bcc5127e1a6057bae5907c4feb2e1f8654e1988cfb56e2180b0e247766b7973ab13b9d15c090d2c2766097ed875f65f0f0dfba618fb3e172401549cb9f94a7570de80cca80672af6c1f656239f436c0c18ad9e400ec91a7ecabb8df5db11bc184d573c0c32484b7d7eb5daea8f1f085fbaafd34af4b038e94b514ca75e429f81842566eb33729448ea53555c0b0b80187f66ad4b5ef5240c11ccc7b968f265e6205a697fd05a3c57d1702c2e0061fd9ab52d7bd4902873b6e490459767b721d699eca0fd1dc102bcd1c7d659a64c81526dd036ffec3c46a0ec7d5ee56abdb6b562a311b3a2f8d99990e009b20678b70e1e175c3b6ff1b6e001f0ed1d9f49649a05b35ff25bce93cf419140cb5af54710f74bcbc5e928dc3d786e39eb502be55bca5728512ed7b26caa7af25814a17e61e0f02cd73120abcfe064f16a78a059c9f22c976a5a6426d8d35670c7aaf1071ce802b0efd2a629b75d8f88c87f6874d033e6a0dc69560196da4523dfdfec71761351c0ba3493c8c5f7ac80580e6aafef9faa9c3e12106c9929d4add849c1f1d11413529a064cb76c604938baa01de67c7e327978605b63cd4f2ffb468ca3ad9956464d105d93bec380b012456c3df0ff33b2db8b3103b3c09653f86a9923865cdefaca7eae5279f88b1240c402e7bde217c5876066593106e7529be93334b0234f2d94ae9cdfebdf8166632e53ca6b1470080dbd58c2e3cf8a45ca1a672eff54aebb18706ccb2c42e67ad1013f491893599a5973936558f8ed2258d57452c0a02cd1be2ada899c814a058cdf9e0b05b6290cd02bf89b8b1d52300c58205b2f664437753237ebccbf67f591a3bbf06350ef7d0aec103d22c653094fee9f4c0c251d3fa4904466dd627a0aab75a4e64afb37340b3587cca0e359ab042c984ecf68cabe6d88ae5f6b85213ad9375c971670d5feb61bfa200a079811e3584ed3bc13b9eaa8fb8199da78a68153d60036ff27398a5e453e500b81762f6a0b9afc025531c7cc999518ce5fb57f5d540afda2adcd445c69c775ede4ed95b45c1c6fca93c0f371c35ce44fb6601d2bc9dc04a425826e1240aef06a6aee9f723b690970a48f22f7415a83e43375c2d5267324355f0877ad9b9a8819ff63c93309be33343494180fad3a271e681d03edd3835ae429f70c0b27595c6ec4b6226686051ffb060f65c14b0d429d3579b4ef493f9ec842477e45d5b1c3530afa0c60120765995702d8123836a11bf271ef6778e86dac302e2d040aedb697cb67d520f122816d77ad92ebf24e430179e55afeba24eff2d6ecee870a95a76d09ab336f85dda3cb2257021124a874c3d71c71f7c5cec6e8d12413ccc30362880d4e53a5a05265cf54edd789ce0dc26beb771b6e91a58e6fc5644128b52a9e2dd44d3d03b51f27e3540535fd94449b3195c7f4dde60f03301b0dc056fea889b83b9d5e4a281f230f28db48e781dbc500c8ba408ad03e9db815315ef8af2ce8b3bc91c0960ca9dfd8cbf74b628e068302b252d64eaae40da1cd35fcfb2f6127e06c8c5b864ec2f1b701b00d686575bb01b81689b0bad54662caec0b99137ce84917c9c81bf321b953ced581a091c0df4bb977d50141476077b3c8ceac860e3702d2081130777f78d898a07403b28ace7408991bc703a3675d93c9702a1d80a2354e958dff60eec0a32c96467f049ba76053a8e8aeb2bc7b92f40787dcb2f76177609e8120f38f6b7ae1bfa4fe49030380d23c595e7b27a0238cc4f42dedc2ebf3470356405970444938668a38022f160e9939f6a0ec080066800107fff47fff2800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7558932256) (instOfNatNat (nat_lit 7558932256))) (@OfNat.ofNat Nat (nat_lit 7558972716) (instOfNatNat (nat_lit 7558972716))) (@OfNat.ofNat Nat (nat_lit 11782304142214828659078358284296652601796712668260072074790517890464751458225928542289284624968765996812741112048002678089795025389911331640796890728502179393689522119143332874603810084871165610020595028946026713249506448560251521936797622466057029669653316491146128319884265437759202601094464119159553071696351777732187514084978377016093099403764949800410108113614930808824394928823960360626125218821780578161506105857227477394417356898392474955039264919936029481437114606510102531525185047321445198663138885808737308504979473893989703475864201310241211973537622216856557620406986565845692644693699238730290672121765934784871103660482202567381968755083780161254055802440278399420636575370622574877582977943708435899645570744179249129812793119041841471565291953665681967086819723612449056214765219817951123273077154070884536916227082975542669790112786988601864795605955313785176444189041444945303466378895885162284473715277656757189951989729756001577788746262340657465168051799436645014144969112026273899937604493754810265659002971950301926405231129335773581082888936339642658142508059189454744339357029251559965030664799422616726688180810004948170308422058066335732798148765811879918332197593593578171993923620819985290987500757104509405429651852786286235037860623988782563494006703425596405778298752062754954647279760302075321706319237428705926363716663944329570314507367074119396369336594958219057734452967215863146793467164594785732454452790052061065912058905435248806597826164967955967958408261443647035579877725101681948349938441257425538141093601356924321126447698533921432647556395471470224291724259982076364828916230583592934665194632743635783118377373234403766049757527304163333224717220972208998137717731422246529149446726028011619109934200601483970032539019842271483698256154975595055746297783340355770794150786824920517167275603365482777647821374909628177412130106160950729902082796480773830983624504249666798273072552508621804103949365358538447192279675686431390321035638273561115423198029702875376858654538859735194842664951203037226790298972411093945857799586592507992607618824466100770116734762837385844090071817911635426209784685663247948371493568889199667478285676350232200755541447983911997419711768782503570575163993635740031304884230161121908014474361685838816897538591567983435014914538586075613539172007572580645999321403058955126665730974300099274844335755564176011734492651123045229068531582375315944403352981094869897076852359101009914874743065306432243092924126117417442588385360662668053548170700907497718079707709618334362291147904918479208433938045090273750934582831051909859458771824936903848592155881977327832610791794488168137204016170942148756410435077697954853464070465981375773253874344508881839742895267749836643219632670415716569667385185122875993069798028572113897896865523876323131081170588934601488270113751980798119362080273353660184899021964435293393536291872680040022472099592914137924086450350275317781833690262075747996341973576877824677010038145896933438312699023797736976985525677302813536779625562799393185021828345727535208038188156683947541839608088032577854316734072099893908111805543843808509214802370938288762287551412716384659790232795712960699083327129902723590981460882310280740610764157642616857148432421368949537181572643770475794088209877937446382519029663206913582118598596645469329675735262480690425103731959564436098255705247558185620646538550318898839473196679330365348820691968623126472001852190738233140441547673005153057391934145241468143564606205502556572723040308492414249259205116989151213503135325783881293849116046536695311514583225580561815461131956448287385130317220746845013435820017027355361671489541864991916601148352347495516014648883579640249941220581436694457953598128561560402982015768328161757533172459553849685408584608289118732337802905007645382700762591670007239453590883622406921380769797133756670504536306024668193874943140999491888369682680473315646086964279822435817654110164628475424982494438563298808100092131574386068054753979161485255021226622801706955454091507204324513145562402651530467421520491566922241278330522274198665585742603952970662882926655100817698891464881560902404082999134462934620635850904995422324572305409656662881435837792763826693586349202664491018999311199113042244249220941683912068593187206043021675848455792810345360609330371833102337) (instOfNatNat (nat_lit 11782304142214828659078358284296652601796712668260072074790517890464751458225928542289284624968765996812741112048002678089795025389911331640796890728502179393689522119143332874603810084871165610020595028946026713249506448560251521936797622466057029669653316491146128319884265437759202601094464119159553071696351777732187514084978377016093099403764949800410108113614930808824394928823960360626125218821780578161506105857227477394417356898392474955039264919936029481437114606510102531525185047321445198663138885808737308504979473893989703475864201310241211973537622216856557620406986565845692644693699238730290672121765934784871103660482202567381968755083780161254055802440278399420636575370622574877582977943708435899645570744179249129812793119041841471565291953665681967086819723612449056214765219817951123273077154070884536916227082975542669790112786988601864795605955313785176444189041444945303466378895885162284473715277656757189951989729756001577788746262340657465168051799436645014144969112026273899937604493754810265659002971950301926405231129335773581082888936339642658142508059189454744339357029251559965030664799422616726688180810004948170308422058066335732798148765811879918332197593593578171993923620819985290987500757104509405429651852786286235037860623988782563494006703425596405778298752062754954647279760302075321706319237428705926363716663944329570314507367074119396369336594958219057734452967215863146793467164594785732454452790052061065912058905435248806597826164967955967958408261443647035579877725101681948349938441257425538141093601356924321126447698533921432647556395471470224291724259982076364828916230583592934665194632743635783118377373234403766049757527304163333224717220972208998137717731422246529149446726028011619109934200601483970032539019842271483698256154975595055746297783340355770794150786824920517167275603365482777647821374909628177412130106160950729902082796480773830983624504249666798273072552508621804103949365358538447192279675686431390321035638273561115423198029702875376858654538859735194842664951203037226790298972411093945857799586592507992607618824466100770116734762837385844090071817911635426209784685663247948371493568889199667478285676350232200755541447983911997419711768782503570575163993635740031304884230161121908014474361685838816897538591567983435014914538586075613539172007572580645999321403058955126665730974300099274844335755564176011734492651123045229068531582375315944403352981094869897076852359101009914874743065306432243092924126117417442588385360662668053548170700907497718079707709618334362291147904918479208433938045090273750934582831051909859458771824936903848592155881977327832610791794488168137204016170942148756410435077697954853464070465981375773253874344508881839742895267749836643219632670415716569667385185122875993069798028572113897896865523876323131081170588934601488270113751980798119362080273353660184899021964435293393536291872680040022472099592914137924086450350275317781833690262075747996341973576877824677010038145896933438312699023797736976985525677302813536779625562799393185021828345727535208038188156683947541839608088032577854316734072099893908111805543843808509214802370938288762287551412716384659790232795712960699083327129902723590981460882310280740610764157642616857148432421368949537181572643770475794088209877937446382519029663206913582118598596645469329675735262480690425103731959564436098255705247558185620646538550318898839473196679330365348820691968623126472001852190738233140441547673005153057391934145241468143564606205502556572723040308492414249259205116989151213503135325783881293849116046536695311514583225580561815461131956448287385130317220746845013435820017027355361671489541864991916601148352347495516014648883579640249941220581436694457953598128561560402982015768328161757533172459553849685408584608289118732337802905007645382700762591670007239453590883622406921380769797133756670504536306024668193874943140999491888369682680473315646086964279822435817654110164628475424982494438563298808100092131574386068054753979161485255021226622801706955454091507204324513145562402651530467421520491566922241278330522274198665585742603952970662882926655100817698891464881560902404082999134462934620635850904995422324572305409656662881435837792763826693586349202664491018999311199113042244249220941683912068593187206043021675848455792810345360609330371833102337)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece225_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece225_q852_oai
