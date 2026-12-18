-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece150_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:44.399332+00:00
-- url     : https://prove2.me/submissions/47969326-6d9b-41fd-b761-b3103eacede8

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
private theorem piece150_q852_oai : Chunk 3813458236 3813746440 :=
  certify 0x1c298acdd75b64e8aaa2810f1caf427127ff1bd02a55c1cde3ed4d32e7d6c69de5099e8469ca596cbd3e8670c32895f8f9de109799e015c5d550f7d8ac3690ce04332a9837d8518e065884cf4e14e4f6e40aaafa4ca9f95a3b685f97eba7031c0e313b26833da1644c97530ec7f18b26f9a0053e9f23dbe36c368002a7ffffc2848494992d3f1d7aa4814eb1897d5f2c803386b4d030d12c3779282a18586a5816c836ac57a20dc527ec903b2ee8bcb2aa7948c929203b590df68da8edcb1fd334054fa572fe74bb95af4a9605f89baa1be488de1d3d240866427f9ee5e283b752960413c6b2f26f634ac813240a1cf2c507ddad49c168e049c8b151af525267ee5240933f08a848f8e626558e03eb78016d518248e3f0207fe48a478b01ce67b6580f6ef0943f75dd690d45033a02fbc2f4a10b2c623810375e14a86b6329ef172c0b59f466dd816c01d8e8e03d77a170c9373eb93b8cb01db3b9bd55944189f0aa5818b82e8a964707a646f1c084ab6b00f7c884fe5a280ef2220ff3cfe746047490145b8f388e8652f7fda381caa86fbe4a085311bc5012e83e8edee606df3a180457b40e45ab50d36e450264a66cb1e65d6463ba3812059fa53be9b6fdd3b1c087ae7b87eff32cb26860467567bf660c90766af24026fd328ef3631a4caa28190ec0c1bc33ba34541032ea06a10c46e3aeda8a050e196073f3a6305b34701fc670425e74b2bc3e2381d650a9af3b716564fc092b66a701f7998178e2815d91174ce741ebc9845031b620b8e5dcf6399f81f8fd8ecc5d8aa703d0156e52d9db80c1f9d8115c9dcb172506272a45039b4e561e76304627a03035b20d9e6f4b7aac30321a3b4375cbb5b5e82012c6a15bbb74e9a8bf021f68b259c57871a728a01f020cbf46128c83b04012c5e4a5ab1bf385e812fae001b2b6347acfc0c44d8f5dd88d012c208195464140b4e2e7ff14d4d01c5fd2c7b43160a9d81876b4471de4eef740b1c08ed0b7704ea5a5718ba480b64ee48b6a0858c7b00cd02ae84187c2a3c9b1d81718e3ce9676335611e54d033474befe6df4b701d2920799ab3cc5cd471370234d94decdd08c932ac79a04b37a01d6ed65cd570400e14bc479abd8e115da480d07342938d129e04fc092881afb0182028058b66815fb44b41973c209afc0bd5b6a7735338ba9e805bf50c01b9c6a44ab44902cf4f212d3dc7474a9fa58192e63f9a4e6cdd3902dbfb3c02b1cb3a1f5e380c540480eb483cd685d1c09192c652820c2013d3596052792efec89c9de23f03a60e066648f62505fa3813054fa174328ba58fc08aa22b333c3d58b310a48184a5dcadca518bd3d023acee819b456e31d599203bf1aaa61e615deab7470347bbc8be25328ca3f8a0624b97677e4e44d3b01cacd14cda28340bba180f655880cc9076818d6c901d05c64e0c093f87b28a030884049345efa9f377133570233725e0bcc659fc15f5424b559b5d42ac701ea2c98941add857203bc29b977bc0f4a9a514033e3914b6691db9c80b4b2dcacf323d3c4f4502b76876b2f1256bc0f8a0771ac932d121fd3a50406a1bf4874ade6f762f11d5ab6054efc8bf1ab31e53afbb434f8bd76479b3221819d2d847cbb6c25cec080189800797fff77fff4800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3813458236) (instOfNatNat (nat_lit 3813458236))) (@OfNat.ofNat Nat (nat_lit 3813746440) (instOfNatNat (nat_lit 3813746440))) (@OfNat.ofNat Nat (nat_lit 38112440243108288683108123192971958094382317918942680491599174767805559849688621689091813396755614096895464129247705253356099492247742630116479696057107552611617802430945031166909668411135261540980408096452135215148830869611753723300602617111972888187657240561446121279138058420937290052340610652613829486488167800944703751992722111637456478108428445015694224902940641277957300062088003660977851336816543511751398470304802242020839505992885974311111144831713769727607501946073625967615654380804272837452092453546062437409482635732926450820327622747504814812510462780774502448696359908619682668628725556020370287639354578737038882229990215251497989591139887911598660032374044565377173238985059530760600545757067242493828233098451601797358387560085561622917004698309675245269801094502723602936521503130302110082774877374108776953021739634288786187016592211912544834611131181612662797549083502074952664399188263770997910522757614056899476314628185723352499470869744862514525179894309152863688256613214192740178300243553818658712089289659466690638854992395778799344004248238906880786264347702155323878510756595914261116823975885895997320683738740781198180519237682308675777741796881248462305589482289682953798917427849544941885842921108734544358775054976983178951786081144259590799859436717465802065333252597235824304707579760386761470006720300085789241857880814457547684195665494571534780909400960025342813683964276119609763650867938207130132207103443525862779720494330284303110818386994414189110347312815296577928730691126322478773309336738453261646984726529009974366399087028793632853326610480376760743407959772400555776038019225991014864628263555507839674108790847321959263885280400492583531425960636887870695177234034994239451185919725083961773545412025198429289965624668596202815876486892838587985400864017939664482087934836135341547087850412441043728729319745749547642346010627404054460325683074274999972052279030023543869145179738943526861339519947518437626045871065220211577304077361528417536412013212456095000230747025288550155113147337661109291035373024174560874523417266321264269750778855591594258470034573595547566976778631638685169188647814987913367482643675202591969847714206881922097349520762458857616149705736195559099220100953391698640069936210087581773669750402966333719308083760085196591166157724444011434933669578516433554596530349146598592724611933690040326532170079585840393581769014466535747140955049860756869614384098035750335307912075022450510021197443695227010895946818691146588284566974854100644009681792869064997139626341045839907826449736290524991112030320543832268360475922240415624641807317155583687637021375718064512257213894644644821314931655626088643514519031346687087932634094545937484022167017827084211539757604048797303594181488349006770980277186374213366813857649187474714172733804881839056550942236134263488512) (instOfNatNat (nat_lit 38112440243108288683108123192971958094382317918942680491599174767805559849688621689091813396755614096895464129247705253356099492247742630116479696057107552611617802430945031166909668411135261540980408096452135215148830869611753723300602617111972888187657240561446121279138058420937290052340610652613829486488167800944703751992722111637456478108428445015694224902940641277957300062088003660977851336816543511751398470304802242020839505992885974311111144831713769727607501946073625967615654380804272837452092453546062437409482635732926450820327622747504814812510462780774502448696359908619682668628725556020370287639354578737038882229990215251497989591139887911598660032374044565377173238985059530760600545757067242493828233098451601797358387560085561622917004698309675245269801094502723602936521503130302110082774877374108776953021739634288786187016592211912544834611131181612662797549083502074952664399188263770997910522757614056899476314628185723352499470869744862514525179894309152863688256613214192740178300243553818658712089289659466690638854992395778799344004248238906880786264347702155323878510756595914261116823975885895997320683738740781198180519237682308675777741796881248462305589482289682953798917427849544941885842921108734544358775054976983178951786081144259590799859436717465802065333252597235824304707579760386761470006720300085789241857880814457547684195665494571534780909400960025342813683964276119609763650867938207130132207103443525862779720494330284303110818386994414189110347312815296577928730691126322478773309336738453261646984726529009974366399087028793632853326610480376760743407959772400555776038019225991014864628263555507839674108790847321959263885280400492583531425960636887870695177234034994239451185919725083961773545412025198429289965624668596202815876486892838587985400864017939664482087934836135341547087850412441043728729319745749547642346010627404054460325683074274999972052279030023543869145179738943526861339519947518437626045871065220211577304077361528417536412013212456095000230747025288550155113147337661109291035373024174560874523417266321264269750778855591594258470034573595547566976778631638685169188647814987913367482643675202591969847714206881922097349520762458857616149705736195559099220100953391698640069936210087581773669750402966333719308083760085196591166157724444011434933669578516433554596530349146598592724611933690040326532170079585840393581769014466535747140955049860756869614384098035750335307912075022450510021197443695227010895946818691146588284566974854100644009681792869064997139626341045839907826449736290524991112030320543832268360475922240415624641807317155583687637021375718064512257213894644644821314931655626088643514519031346687087932634094545937484022167017827084211539757604048797303594181488349006770980277186374213366813857649187474714172733804881839056550942236134263488512)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece150_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece150_q852_oai
