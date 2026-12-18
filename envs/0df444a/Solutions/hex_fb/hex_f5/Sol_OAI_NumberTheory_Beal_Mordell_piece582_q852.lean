-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece582_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:45:20.857549+00:00
-- url     : https://prove2.me/submissions/fafc9b2d-b8b1-4024-a82b-d24b96aa54f6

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
private theorem piece582_q852_oai : Chunk 30040320484 30057183492 :=
  certify 0xc000c3ffff9db3a2dfbb95dfb7fc84b02fcc7aa1dc9c2c05328a0684ebd99adbd9ed9817240da05fc3521613a17f22812169057d71199c223b1c01870871643316ec858601f882b8f461440d9104071b5f1a606ff0d781c3960686caebf51b539ae409fa8b28a3e4a071dba281aeeb8579cf17d24ec00de66f9bd0562b58c860110213b387c6dff63f00adb8955a46c671c7f01a4aa0454ee99030a8b3f800317ffff800327ffffc576f1f4a21bd4e139c26815d1c2bc99ebd057b634900a25f4660feb16a5d6792024465bef58753c2559140d3e44bff94a98451ab8e02965818ff542c4c8f040ad7b7ec5346e78d6d22803884abc1d8bc84801c503c8572c299d399d35a181c4408ddfdc33ea92fc0b1d6dfaf98019eee7e0190f51f3fe931180e41cb03586a61d3fcf4b24a1225803a3da05a41a072b0fc06dfca9723a2c6d208e281f9afebf47db2c281751c0cbdb8ff450479162d48e06f6737c0bb73469e24c70085537f60dcb96e3df8a07aaf51af02f81c4bafc07dfdd768d16acce8201d4727b392261c3332b0bb56401af94a5118a4f26dfe2be444e307dcd04b9140fc507896a1eb9ed36e281ae974659e1aebbce4c5a22291013b21758b7f3def58c0d79c97edaf4f3a3364754006882cab47fcada7df93809f7bcad81bb41007fd6f10c46b6a73df81f0887f00effb32447c5faddb837dab05fa69b266bd82abaffd70875e8198aab9f5c0439d1c7c8a0012dc7f00064fffff00066fffff8cb324f8b6e004a363c90065325159cdeef2e4b8a055db2a89ccea09eb3f02f84ecc90cf9a17d868a077c502dcac40aab70371da8865dc35a16f69c9a0719ef5153f321943d514030ba8dfcf9cb20528d8e000b6271a69c9803bb00ad5a8cbadc7a16848e3805f359054680026b9030fb1604af29281fda8a5805bac0cf378e4c9863d12c0faca648c9c3f4324b1e480751294e60646304efc0764db9fdb5d60f15ee281e67a99c9754a6df16a49036e616e7d71f41ef7eaa5819d35ac9cd7a38c53d00306f4647a7f7f8e82f9204001a3ffffc001b3ffffe9e2c2d5af2d1b1d525240ed088d2878c2d3780628056e7a5233b0735bd611c0371c2d7a77af60e3d38e06e9a7dd16e583dea5040dee98130e11fcae8e6281106c80efe313460e41025167cc1660c1bd493e3802bdfee029843c7cefc0800378000e7fffd7fff4800017ffff8000980007 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 30040320484) (instOfNatNat (nat_lit 30040320484))) (@OfNat.ofNat Nat (nat_lit 30057183492) (instOfNatNat (nat_lit 30057183492))) (@OfNat.ofNat Nat (nat_lit 2831899356644740078755364955121074351297869943640888107272444181562333856577874014324908569144432195609470636140884980931346000544150167685086680017166916230090101099970329583854597894503639903510043574930570978589234557880003470036459100409190634796625399452958289377987697207428358260298073187234749235001208270615778257172975939753152630026238460520662590955103666753238774764318028107190018274228493767545218334099607056448167825476852240476788467179291174674036250432036863606520818261382796047342932034591087791976162645541260809299985847524536725126029205069289809432497397292032370516630919695986771143631438240686836341188645821049960818138444997682100483950668594778870392569823047308637888519892165418687138212581020025432997779706079243288713040884199700804738784927374723035152746147439738480058649474399326645563744392420489636846956738527934088113993917570195845630038850958821205067432027382087213876317301344029537898534886783211427229984512483628836091705017099741356470391760063825100293825094543603671143210803026687197780674301920260850184568315787100083101061979968059764448327776803324940148236887337020379177646682393269808923545801275972583892435578120035399910092183976980964730929815714433883105259784351217702485688704716029225429993647384895221456209808884275330834281489560044889533608562627612135402574323298610963177262525872767914464400188929846846247484202988007034251054149617747040945070500130320905420466111069407588770946983874014865624729095337415303480141013167823283682519910705096021537031468428936455956558494653307839460669116922037853642163693322874398441132879507332699993076829710387511759526754393604831767232309004991566647153820914721764605658671493460774302127276389513384012981721176052489064213425892524658553090441282425081609419190639501857850673309770007286338913204664751212874758902162265789594494252033441411344251534220703502956761141783490934715543407558329095555380166201256595695642760327649080046318537587117598342557944899493955437522218307644827854392476860329738270840781491618066378157362607275715983795496533298949108059887632391) (instOfNatNat (nat_lit 2831899356644740078755364955121074351297869943640888107272444181562333856577874014324908569144432195609470636140884980931346000544150167685086680017166916230090101099970329583854597894503639903510043574930570978589234557880003470036459100409190634796625399452958289377987697207428358260298073187234749235001208270615778257172975939753152630026238460520662590955103666753238774764318028107190018274228493767545218334099607056448167825476852240476788467179291174674036250432036863606520818261382796047342932034591087791976162645541260809299985847524536725126029205069289809432497397292032370516630919695986771143631438240686836341188645821049960818138444997682100483950668594778870392569823047308637888519892165418687138212581020025432997779706079243288713040884199700804738784927374723035152746147439738480058649474399326645563744392420489636846956738527934088113993917570195845630038850958821205067432027382087213876317301344029537898534886783211427229984512483628836091705017099741356470391760063825100293825094543603671143210803026687197780674301920260850184568315787100083101061979968059764448327776803324940148236887337020379177646682393269808923545801275972583892435578120035399910092183976980964730929815714433883105259784351217702485688704716029225429993647384895221456209808884275330834281489560044889533608562627612135402574323298610963177262525872767914464400188929846846247484202988007034251054149617747040945070500130320905420466111069407588770946983874014865624729095337415303480141013167823283682519910705096021537031468428936455956558494653307839460669116922037853642163693322874398441132879507332699993076829710387511759526754393604831767232309004991566647153820914721764605658671493460774302127276389513384012981721176052489064213425892524658553090441282425081609419190639501857850673309770007286338913204664751212874758902162265789594494252033441411344251534220703502956761141783490934715543407558329095555380166201256595695642760327649080046318537587117598342557944899493955437522218307644827854392476860329738270840781491618066378157362607275715983795496533298949108059887632391)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece582_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece582_q852_oai
