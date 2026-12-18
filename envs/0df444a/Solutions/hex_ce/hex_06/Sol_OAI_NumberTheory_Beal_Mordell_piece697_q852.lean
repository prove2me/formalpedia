-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece697_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:49:33.136224+00:00
-- url     : https://prove2.me/submissions/76d29c7b-4fd5-4c55-83e0-18897e87ed14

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
private theorem piece697_q852_oai : Chunk 41599061896 41641968648 :=
  certify 0x30000d000081465307ba415c5e24103702b7b35205b06e34e658045d81593f978c4a2e04901b1d6ad1a53d53c0ef592007336da5d1853580e91405915e8c7c64bcb01e80556a9fd4b885fd0970c00ea8c5095cf920107e053facbcec587fd59bf00706e71d58c8f6fd1f801e96bcd451ade7076cc9020009a0000dba90ef37ed9f0457a04001340001d2cf744aba1fd0d4a4300e6fbb33583b966958065804c3f180282ce872425c903cfe911d51fb3020b2180676c961deb5594b1445023f2773f2990ca71de18024ea5dc55975e9c3d00481da7ec895f06a01d99020a047d6ee6cd924085b5e81914046c6e064e81f7531d1a893711400d3d02b9b075015c810004d00005327919ea65cdfd42fc501cf4bb04510f945b2619201919d730736ab68e8514034c28c9d1376a87c7e058048680f519fcb6f40800258000238d7d300e375da01a2280a0c0800258000199ba94d3d96bc7e2b08e00a01e7456ecd004b71c700154b84943109ce3a18a01883330ef6f62dcdb04015a9b9b1da088199b8600d6e3911d7fd84fb5c676ad6402c308ed949fd265c7f00049000003e078330d0f1ef4327c903c734e6fbaa511104d8a01637451837553429d1140725310beee1e876ac8601a2e61511709818e921240e23eff2b2f0aae707e00e0dbaf8807badf2f40f527cf4396cac6600cfc00a4856c01d62b14050602830200092000007f5822144f890d01f8100046ffffe1eb10431da06aefa72d2c0ddce5d088899458428996014cc38fc255a295a0430051f5f1b43c0bf72978a07be927dc8cf624b03f01cb7ce9b832faf4ed64920174cbb3e07e84363b00b82f50770fd8ce5d8e3809a9e21ec3d85800ec0800237ffffaf26b5332e41753624696003740c6db921f0991c30333ad17dd8e43786d78a020e0cd2ef5d0314e40aacd7a6c52fbddfc6e28100044ffffd21285d992f411fdc7412c0e02a7e5e200d50916081d1200c2bc2fddce1c450200089ffffb09ac6aa3a8b01e823b39a019523991986ff210144701f9f5fb4f168109208207f9d6b4f7bbaf0d924c7015082231a42d062dd8100044ffffb3c28dee6ef6b92703c12c072851fc54a795806d4596005d65361b98a666e4d1403a299782f13cabc2348e03e7c948c36f3efce3c30094fe6a2e35ecf081f81d8c21b85dda3430afc017d99664010e5cc7606f38acf135cdad6f451408002180009800097fffa80003800018000c8000a (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 41599061896) (instOfNatNat (nat_lit 41599061896))) (@OfNat.ofNat Nat (nat_lit 41641968648) (instOfNatNat (nat_lit 41641968648))) (@OfNat.ofNat Nat (nat_lit 3675973465305106679355290314891779768938309570454146752897710369153969395251905253488738824879161942451049497360331398008856549401889735278928784443836323093906594197592053372669604581210727625505995029477123539250986544671518002906404241643782004249907660822896884996874377161372206338925417731670676845272649749372064041418213225145362174148187653371864970872059331410786102726548173864864628426890319821316795112200032916955991169557624221073602342161636112882717751260624277088376117312481294443408279239526968338144070568760591058595546107171989987340884666759382488003206928758378191875304990437812680989904919793214979781555086425513795067449583974520310992165985601489602643356937598032082980187808847264765281203333239189730376749162927709454298482002318563073566931276655587864856848531732401038896802823312453782611937420486100044539723372519966691726255214845533185991519991470188686488546286274887756689708435825226245059518759810532565122778833727798125534391736305644068713252914503179686781570444043255775696013135360936161314534599983971437115430747767232457439988024795145976840694924625552011923038284665613882203305324150839593169267914287145236420252941102119571360670848608776382755187958148112905025962091979067681820212418658130784392690277605650454004561981342577799842752522571556616567156434336987882687239570365659310629566215050372508467533852571200626906726363787584135340941329878842144640226667717658848685938372884527843906306718936434358614912916068659066171352865651206994744174403430693393872658809609302641550683368391351013495759069599488970839294217722095855712010645332807195614764444176035120973316888749977354210662645374577681018947477116058740649175366080021025088607433366489425067452122225836625567967682067216794580736023110870105524424788231025710205278228256645337713555745652595714666018215512147923099145252086679556691742118710200564074172836810010962237776541437551548914674971101771630920645739212505656202590569943610961071801747924403886340209777209234612096667458309976603234787087206276002337854286203598404255314557920989672952096720286847467472297767682276899675926167562) (instOfNatNat (nat_lit 3675973465305106679355290314891779768938309570454146752897710369153969395251905253488738824879161942451049497360331398008856549401889735278928784443836323093906594197592053372669604581210727625505995029477123539250986544671518002906404241643782004249907660822896884996874377161372206338925417731670676845272649749372064041418213225145362174148187653371864970872059331410786102726548173864864628426890319821316795112200032916955991169557624221073602342161636112882717751260624277088376117312481294443408279239526968338144070568760591058595546107171989987340884666759382488003206928758378191875304990437812680989904919793214979781555086425513795067449583974520310992165985601489602643356937598032082980187808847264765281203333239189730376749162927709454298482002318563073566931276655587864856848531732401038896802823312453782611937420486100044539723372519966691726255214845533185991519991470188686488546286274887756689708435825226245059518759810532565122778833727798125534391736305644068713252914503179686781570444043255775696013135360936161314534599983971437115430747767232457439988024795145976840694924625552011923038284665613882203305324150839593169267914287145236420252941102119571360670848608776382755187958148112905025962091979067681820212418658130784392690277605650454004561981342577799842752522571556616567156434336987882687239570365659310629566215050372508467533852571200626906726363787584135340941329878842144640226667717658848685938372884527843906306718936434358614912916068659066171352865651206994744174403430693393872658809609302641550683368391351013495759069599488970839294217722095855712010645332807195614764444176035120973316888749977354210662645374577681018947477116058740649175366080021025088607433366489425067452122225836625567967682067216794580736023110870105524424788231025710205278228256645337713555745652595714666018215512147923099145252086679556691742118710200564074172836810010962237776541437551548914674971101771630920645739212505656202590569943610961071801747924403886340209777209234612096667458309976603234787087206276002337854286203598404255314557920989672952096720286847467472297767682276899675926167562)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece697_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece697_q852_oai
