-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece673_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:48:40.244381+00:00
-- url     : https://prove2.me/submissions/43d1cf1c-7c2f-4ce3-9118-4a0e5caeef10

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
private theorem piece673_q852_oai : Chunk 38186041416 38261128636 :=
  certify 0x3b8dc9259589f68d9231c09b1525772d12e8844d8e04000540002c0013c0005699a13c4603fc576b2dcb02000a60003a000ae00049fffc5fffb20006e0006a0006a00066000620005e0005e0005a0005a000560005600050bfda641f18aa5af7e069a0134bfcb228ec06c4c34702660222ccbf9e915a2a9204000cc0009814a60a70653801535dcb00b72bbab376c422d92be58100049000238dddcdc03caefe2f23b2c022f62887b7280e21e28e05804630ea97dc2b2f040db5300e05c17628272c9606098a1b38ac5412aca7240256688f4293a4e5deea48018a1ed1f6c9e85a2c102000a20004057fece3d33cceed782077c07b70b082aacef19cb00191611049518eb302165801cd71b8c1185ffd2b949006f1014ec75386dceae3803233e5b6570abcd8ec5039d47b0308047b886363814171e1b0642129898c502000ae0003c862b1a0d56774ef462380931a04576919b4f5d7c900b6d77a1b30e8b8c15c6581cfcd3bf4552dba83f450372c71a72ce2197203a3803c2bb62653ff00244c500ec5251b355830c14fe3810005b0001dee20c79c795f1dd38832c08c7ab223d441683185e48018dba060b8508e79151c02e8fd724e35777b95d8e018676e1a95ad9823891408002e8000d42ee256890705d7fee28182348dab08fce191b7f2c02014c8dd1c9f4c8ea88e06c3f9479f508ce87527240306d37b0097d4fff962481ac528c0cc3d23a5dd0c0c8996b097637730d208e005d59363bcab43f299140284c5fd7a4902f45ea28075169341471f57024100d3c0de52925a094d48a07ab9213c99eab005a9a0b53320af5afa1800ccdac63c6d812e470c02c25063ae4851e017860651cc9ceea02a663b00aa564c28e936b27201034ebd87ae7deb2f40f708c0a7018f8471e810005d00017b5c882f4361232467c501bafa0067d36f7857a01c4a676ecf064b8b6605cf02a781a561a60196a0643b5ef3f316f8a2ccc93408002f8000a14171bcd45814c6b29a9603b6276ccf228521e3f00766bf7a6d47150ac5a38040bc7c3d4c6ec4dc022ad480f1deb44387e067acdb5b67879333b01470a83ef4743bb8c8201b84a271d8005e9a5040a90ecb0bb6c0d1d8acd9606faef267f864197af403c02c0e40c266777d709600b4fe5194244b3370272e8bc0bb8718654a1818526ac227fac19b902000ba000259ff1fd3e7bf1da4df89200fd70e9e5ec80bad9e24b00c8fc7de4fed9ac3fbd92023ac6498b6c3cfdf52b2408002e80024800188000780006800038000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 38186041416) (instOfNatNat (nat_lit 38186041416))) (@OfNat.ofNat Nat (nat_lit 38261128636) (instOfNatNat (nat_lit 38261128636))) (@OfNat.ofNat Nat (nat_lit 135194192888803954547848314019142682510645108311498951305543250760158969821847625522615495014241767738898412669003420292039354033278501620145946085792482073252258753232435447985753885072131480903065268109244798256441300820756953618262775442106492699259235865356001191923781016205493579321506574205002266916681704892447427296138132219513806232712143269730966075819301729314200436424009091639157893796482560551808130814133449477384482929789667577604591606315994471382290747110752142471815538811325170990119920847310858150038478650248366518937610309569087486099812323834356436029277704359516259006085304621602107039145796189804106639213818020933985738767399765938514125523887652553842911121313535478090887350424455902190294553629663495729457422120107342208836464059995557779688064029629397664348344545006785552743278570230518899979519701360878331411305900366816083387633653988683456809162257189640190571865709461499400138467860594749876975314928420192065430491972333729618546056728171963537655812960434551101107721938412544905369511760352603394111902488622764804251266360952266812453365311399560097341236219263741389425231918004773756871730134842553893391506984576763978151735182145294043578883099913051058961457421534921613111205021359732304767618614138251117918295881399169295385715087421694802283616018804791545961590334247572102508316160373378003110468467345049199748848212504380427656713057859869958641910257118072425750914777038778834511684200996268845771966198443398030197117233807540742763636472409986960580574487806843148786214436847109250660556134268508715417666323294036771741967150867376700390028515938767802026056708433045329466999837409349129014183645400953736340839383851304504260119542673773561857219615546670455398914041225661401158035230882857556086913084869481916185760585309340185610088317354974068297506475190117913965773968853628195676852470348513939114812976295968909392548113933594172485978771920678626056006041383302954857531393618664394937870929355370890415717914601137284452850459386452968371455799009339852893811060662452771590590772894761520207809722966564376450387134683356341860791749292431343728152349036016297173655701522309813320307669289944837934806880021451740811877649621712905) (instOfNatNat (nat_lit 135194192888803954547848314019142682510645108311498951305543250760158969821847625522615495014241767738898412669003420292039354033278501620145946085792482073252258753232435447985753885072131480903065268109244798256441300820756953618262775442106492699259235865356001191923781016205493579321506574205002266916681704892447427296138132219513806232712143269730966075819301729314200436424009091639157893796482560551808130814133449477384482929789667577604591606315994471382290747110752142471815538811325170990119920847310858150038478650248366518937610309569087486099812323834356436029277704359516259006085304621602107039145796189804106639213818020933985738767399765938514125523887652553842911121313535478090887350424455902190294553629663495729457422120107342208836464059995557779688064029629397664348344545006785552743278570230518899979519701360878331411305900366816083387633653988683456809162257189640190571865709461499400138467860594749876975314928420192065430491972333729618546056728171963537655812960434551101107721938412544905369511760352603394111902488622764804251266360952266812453365311399560097341236219263741389425231918004773756871730134842553893391506984576763978151735182145294043578883099913051058961457421534921613111205021359732304767618614138251117918295881399169295385715087421694802283616018804791545961590334247572102508316160373378003110468467345049199748848212504380427656713057859869958641910257118072425750914777038778834511684200996268845771966198443398030197117233807540742763636472409986960580574487806843148786214436847109250660556134268508715417666323294036771741967150867376700390028515938767802026056708433045329466999837409349129014183645400953736340839383851304504260119542673773561857219615546670455398914041225661401158035230882857556086913084869481916185760585309340185610088317354974068297506475190117913965773968853628195676852470348513939114812976295968909392548113933594172485978771920678626056006041383302954857531393618664394937870929355370890415717914601137284452850459386452968371455799009339852893811060662452771590590772894761520207809722966564376450387134683356341860791749292431343728152349036016297173655701522309813320307669289944837934806880021451740811877649621712905)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece673_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece673_q852_oai
