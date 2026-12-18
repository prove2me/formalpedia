-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece444_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:40:35.98375+00:00
-- url     : https://prove2.me/submissions/8a048358-72f9-4887-9e73-2ba8e5a6f8b0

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
private theorem piece444_q852_oai : Chunk 18825753096 18833348196 :=
  certify 0xfc7654239dbf9b123747005a4a44ac540856f0da381db657251bef33939032734d8e09d9faf9f8202830141d292e9c83ec964b8a00c3e3fcdb0578cdb7430331f2fee9a3cf9ee5f8a01a39358933e11b73bf017e4c63a7f31c5528a1818bbe2d3e3389d7ccc1033a27ec2b938bb1ee82071e71f0124467af4f400fa275ec484a6ae76062d41612fdf1946db14700acfee1363aa3676a82000f53f30a9082499961134051c958aeedae2b557e068b2bf709cbab47f3fd2401ed9ad25b460257d7e04351542de6018f913f02000d9ffffe00121ffffc5b71382b1d7cc3c9f9a5807f566afd0b350baaf4b2c01f1d2c7e1946b8c17e01a49b8c2a699da36dcb24012f872a4deba89bfc18e049d9a3ed7eac6a8d874703947cc9228b6a4f5d807472ed244ac2cae3d036f06fc0ee9bf422e82028302b9f1d8b3b885afafe4a580d5fdf770ee5d1edc00fae82bb8bb79b677e01f54c067c269e4f2f40108d8b3c8a47f71453a481c4a625799e92513903279b54e8dc0562ae7a3802eacf2aae9807fcc3d1c01d1efb8ae5a5f17d2080db9f459004927edc037624c124e2f1bc9e8100094fffff9ef2330c8c713f75e952c030b5332c063e30a8e0e480765799ee178e44ebd028d4527fe2e98fd2e86380cec726bf58f9b6e8bb1c07564be108e5856f6338e05973c723be5e9a3d74303467a0b2e74b8ff72063535836e126ae46143036fe7293e4a38bedfe929a0441c3259f62b8df9bf032d248361a0022d5d81b30eb0e960e56edc0275ca84f6c8fc0b76043b29a4922fcd1ebb040a9f4bd2d215ebc1c8184305740a153040f4f1c00db850f651442609d8c97ddb6041e509560c853f8e3f8004b7ffff02c781b6fb2c83a40a280521892a0a0354c2597c900d12b4cd19e1886a02ba26953dc52baacf4034f513d3024c14747e0210bdd5fc45e7b213f0084e117658a732b477fbaa32d80486331f5d44304dbf7c48afc877eef1ba0429600880efa2bc78f90899f3fb5703a6148588ada4e69e400263ffffc4ad1ff0c3b1102b5b34b02e8381d133778afd40f92021e6f25ab2b89bce11b2401ca0a96fecd398f0a2280bf6e545cd7e996b9003fa451e86835516df81375eb2e0ec8bd7566cf2c0f481ea6103d3034aee28180a6c0709c85acb903e56e907f582df205a18032b2792727ea34973e850c36c0376695f5c034436dfa96f5611afe042a1d132403bca8dbd53537bf7607b177d68034a925fffc7000e86e35e437164fcbe380722114c84b1c6cb78004c800018000c80005800017ffff8000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 18825753096) (instOfNatNat (nat_lit 18825753096))) (@OfNat.ofNat Nat (nat_lit 18833348196) (instOfNatNat (nat_lit 18833348196))) (@OfNat.ofNat Nat (nat_lit 2706476608524908557610622194393831594946815090093099537111299572413569611464596794868702479337146417219572091744177288440049649125959615508886020681011192746866288889852854993473184507589659569677927457474051316718167533031538681317025917835922192955398231537143667965503644178652687587847208738333520327927921132143682777919603568670209625834613591643366817996733126687007605067152305253518535210862653787754936659506296041926150631576023838843073163894722907422901663634134444697452007276220651157938413205431064899335482877510253829361315611321864242614938271297234822943524763168612290428935642097265452768145797056530286237408942804095036440516431728221464552306133235094543091810266374679067565993801566543449637190240564971610807998753288116198892468579004111433532535327658857476804638581465281008148693114013468171394382171381479780149661489629037864176990402246477100303428346968891361918492616248186203187295544331781811611424957350298069646811085554494030186144489662172090031011465815040641400072036926643989347005962228164622770834520069897070873305889445325220538964804269722484336052469693515384726230242606160509586466393408493458237353815420458343108944467583348445951867905663253368171312093459778288180644963076441683270711794425637794235848519134693960391718247694926092459083482847234023385733286001806459101537164501148913653485570352028610392740954499114014792902488494547592360693003662628419126057485698329062635139912723941772529275293838926762240129644789771698467853670011322643279614265095146219148726726700903485618445469023691895218517438721616948214107847846058688607105743808824209848048333358277673344501622299264488492113074324618096169907770092726166758148744731111185655407811012621391475172341195572190790900720600246428268614811705112885549019017498469855200284967463318997955947094352082424677907275805489257391439606756914811755719426233353695782456665039912452538363379747692738578415631025387425807143730299539381100106709042003981583425968863769609571554205088781049789245244859753367726278554057332052410899228132177594961582525498945834661862996353243681073734444498315383233001265286411991991146767805272118455404918858401933703284466779885155816627854454548299158806996017735354810372) (instOfNatNat (nat_lit 2706476608524908557610622194393831594946815090093099537111299572413569611464596794868702479337146417219572091744177288440049649125959615508886020681011192746866288889852854993473184507589659569677927457474051316718167533031538681317025917835922192955398231537143667965503644178652687587847208738333520327927921132143682777919603568670209625834613591643366817996733126687007605067152305253518535210862653787754936659506296041926150631576023838843073163894722907422901663634134444697452007276220651157938413205431064899335482877510253829361315611321864242614938271297234822943524763168612290428935642097265452768145797056530286237408942804095036440516431728221464552306133235094543091810266374679067565993801566543449637190240564971610807998753288116198892468579004111433532535327658857476804638581465281008148693114013468171394382171381479780149661489629037864176990402246477100303428346968891361918492616248186203187295544331781811611424957350298069646811085554494030186144489662172090031011465815040641400072036926643989347005962228164622770834520069897070873305889445325220538964804269722484336052469693515384726230242606160509586466393408493458237353815420458343108944467583348445951867905663253368171312093459778288180644963076441683270711794425637794235848519134693960391718247694926092459083482847234023385733286001806459101537164501148913653485570352028610392740954499114014792902488494547592360693003662628419126057485698329062635139912723941772529275293838926762240129644789771698467853670011322643279614265095146219148726726700903485618445469023691895218517438721616948214107847846058688607105743808824209848048333358277673344501622299264488492113074324618096169907770092726166758148744731111185655407811012621391475172341195572190790900720600246428268614811705112885549019017498469855200284967463318997955947094352082424677907275805489257391439606756914811755719426233353695782456665039912452538363379747692738578415631025387425807143730299539381100106709042003981583425968863769609571554205088781049789245244859753367726278554057332052410899228132177594961582525498945834661862996353243681073734444498315383233001265286411991991146767805272118455404918858401933703284466779885155816627854454548299158806996017735354810372)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece444_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece444_q852_oai
