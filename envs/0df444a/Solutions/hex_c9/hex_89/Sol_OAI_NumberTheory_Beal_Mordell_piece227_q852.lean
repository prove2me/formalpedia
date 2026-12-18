-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece227_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:38.543083+00:00
-- url     : https://prove2.me/submissions/ddcb2279-85a4-403d-b1d3-83905bd03e2d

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
private theorem piece227_q852_oai : Chunk 7559563076 7560172624 :=
  certify 0xd7b51421cf5e18bf3f029b66c6a01ccac26a2665813a19e067cd4dcc4241031d3886853d5e0677a04516c4914efd74d3174702d348bedc5cc53e1798a02e58fd7fab5d63de0518245702eab6fcbe72770871f582fa405b6cb65257bd7cf028ffeb6c0d87ed5636181b651fea8480a7c6fddc90152aa04ace7405e2325567811a83ad6804366b4e1dd94f33dd15db5ad48a02f076804986881234eff9440b8738de78bbe15d1e7f89edbf7cc883a35750c04c4de115f27d504c75ebda606dd29344b49a0db6f1b3e840151d24730a979207b0374bee56dc66bb03c1ffa7d4c88f3c7bf93b9957ffc76e5a4fbe63e563811c8844e0dd2ab89eb31a2037f32422ea281feef6befcae7ca4ec0adb189651d51cf6ff66481c8d6693d7d3fa67bd002f1b6da6c602f4b33238170458dd0f36ebfbb7f86a55a36743cf8d618f55ab1650b94fa296ac67fc46590a2550034915c6608917726509dc55b20d510cbd4901624d08b6456196d9f806b72670fdab2674a21c902d1a6a18b78775c567bd505b3851a69a87394d28f487a9eb559d96f63a3bb6b2fc1d5bae05ae2e947af55ddb6f0b7dcf30e95f0244d462580e19e2da9aaea57dc4102dee56d781ea7637c8c9e7809853e39dd569b175f0c0d58c54dd5232666063dd551ba3b2c82c931404645f3b86eef4a80c8605ceb3ff8f257c53a99f9b465bd22c119755c8e653957cabf6afdc4a35eef8750d720d7f540b902a1bd0ebeb0dc7fe8b1c1baa24c267cfc05b966a8a111213fee6281000baffffecc06b9ec7e1d02636dacd0117dfea85fc37935ccf6580a01416463cc6b80bb092c0a4fe6bf7c45676629c6481835535a5d8d8dee0f392c01edd6ad5551cdc4e27648135c4bba04d848c610472c09e62f4cb1fca6616cf096057fe35753af6d8695072401168afd5b343d1a0fd8e0165fd84334560b9772b24053cbb5bec41047fbe8e4811561b44f6d54c4d709c901db3b3decbcb62aeb0c9201da56ff5f9c053a35f140e1891181fe7bce7bf62801753c05f30eb26310c50277cb09227416fc18659204ec746a2fe29e10947524062c3094b298af7e4b8604120b0ce9866d71f631405bd253c965d9cf6908604346050d3d623cf42ac7023e3f613ee80f7c7e98a072a170d564ff299ca4302056e2a5255d34ee978a01e86a2dfc1428cfb5040d22c3533e01972536081b29421b24d00ca2bd02ee131b71829338d061818998673270a89336fc069fece298742270e7e0415e631d612ab91a5040f4fb925b33e54297606d3cd27dc7f32149bf024ee31c2fde55aa07a07b7725c306c8d40797d240b17424776b075ec1e81baf5e12237c1f20f6bc9010edf5f153c65a06589b9f3663fdeee40800ca800537fff67fff3800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7559563076) (instOfNatNat (nat_lit 7559563076))) (@OfNat.ofNat Nat (nat_lit 7560172624) (instOfNatNat (nat_lit 7560172624))) (@OfNat.ofNat Nat (nat_lit 37482645201937420734850115424180865910237588701296452879000309589391795347282662950547194058615051215148275637476605937968113359020303511868995756518331385215034192320127085985276139055464670544788895310736013204765515222167882833116479843075636852250229447956590306155589617597850554994015497086025526603864425294066835066154491019809965323968121677681298655746687516519223349473126536154166731116696601466955851452484010983925429814663369633902704193572139942053048073129892234843406403642404653960375305386277816479112565953782008150059458485108494865661400814790285726485445088430883641076073202996467661854304053138607834250112129000167822403692901743368761469661185753949992073862479222999632997448782258849169568322153387828350312961810447151680141450772036284779467481356944804367449314284500456264351787263022864447951351581330557119395034627040889226361654032847547844472628352290266590694668591303372075520348584713153019844921188599098709856248079831812579539288447143071455156215487937449418564810532086359728112400219789041700798969692911701218728411810639922212269255252712037181430194955835862694640607519530022574254837834626212341517382132382072416184924576040862605388525653404907605450520502116065299835573161321438192891328777989298218159496934507175419115785465251906689176067322822986552266493734697113073108714243309987818026276558090801015968056942157702299846854936959445181587064446844170841567382965673483227646566086511597645913363136040757012747410266495580856079532712716605253283910130956908468674647782715794806815906498005599949874942512055649921142870980261270081364141886849292722913215662176751368791981370237048493299695177371623957032340014110367066306004956889655807606351278039543602999030181386567327509560115116612693592582970492330686010798673912944860405408598227801439465039298025913724704875108188895343412938021311758261383680138846610029757147977569466607352899174890404550781071233281318427615155411992490179587839582321279599148561029219090560294928980848198778576735286851221284003012716729563495895470475672127604352473323162091511957131268029363568273998516304678289765015161017058146656153172979461444923191584427143907294525303969776234571671584271308271708047081808496737807201678420071553323137709239303448162583395452379462023839425581920079499149227105903892499404795644093124726366003090050111040682601224900897475602338108529090773348093008526442497) (instOfNatNat (nat_lit 37482645201937420734850115424180865910237588701296452879000309589391795347282662950547194058615051215148275637476605937968113359020303511868995756518331385215034192320127085985276139055464670544788895310736013204765515222167882833116479843075636852250229447956590306155589617597850554994015497086025526603864425294066835066154491019809965323968121677681298655746687516519223349473126536154166731116696601466955851452484010983925429814663369633902704193572139942053048073129892234843406403642404653960375305386277816479112565953782008150059458485108494865661400814790285726485445088430883641076073202996467661854304053138607834250112129000167822403692901743368761469661185753949992073862479222999632997448782258849169568322153387828350312961810447151680141450772036284779467481356944804367449314284500456264351787263022864447951351581330557119395034627040889226361654032847547844472628352290266590694668591303372075520348584713153019844921188599098709856248079831812579539288447143071455156215487937449418564810532086359728112400219789041700798969692911701218728411810639922212269255252712037181430194955835862694640607519530022574254837834626212341517382132382072416184924576040862605388525653404907605450520502116065299835573161321438192891328777989298218159496934507175419115785465251906689176067322822986552266493734697113073108714243309987818026276558090801015968056942157702299846854936959445181587064446844170841567382965673483227646566086511597645913363136040757012747410266495580856079532712716605253283910130956908468674647782715794806815906498005599949874942512055649921142870980261270081364141886849292722913215662176751368791981370237048493299695177371623957032340014110367066306004956889655807606351278039543602999030181386567327509560115116612693592582970492330686010798673912944860405408598227801439465039298025913724704875108188895343412938021311758261383680138846610029757147977569466607352899174890404550781071233281318427615155411992490179587839582321279599148561029219090560294928980848198778576735286851221284003012716729563495895470475672127604352473323162091511957131268029363568273998516304678289765015161017058146656153172979461444923191584427143907294525303969776234571671584271308271708047081808496737807201678420071553323137709239303448162583395452379462023839425581920079499149227105903892499404795644093124726366003090050111040682601224900897475602338108529090773348093008526442497)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece227_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece227_q852_oai
