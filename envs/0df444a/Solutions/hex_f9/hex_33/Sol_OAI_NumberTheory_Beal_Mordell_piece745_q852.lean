-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece745_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:51:15.411657+00:00
-- url     : https://prove2.me/submissions/1fdb1901-b78c-439a-b878-5471c66b7505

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
private theorem piece745_q852_oai : Chunk 46738071576 48781631217 :=
  certify 0x300016fffff00046ffffe86998af29eed81280d4903e8705fd980c50779bb9206ca5b560ca07853ac247035393e0e65517174b2e381a291fc231a62693f410200091fffffc6828630782d0ff06a9202a4ec8b86e0157be72c70200099ffffe000a1ffffc09f8ebfb162f717d363803302884ba5d791d49c50378c60b114214f06216e58100054ffffe0fe2ab259aadf1c6e8c903ee52a5505747ddec7da58100059000190005f000270006300032ffff0fffdd00002fffff0007700075000710006f0006d0006b000670006472f6699663fe1b812772c03d8fb6fa28224b64e4a6681ee197f602728199ae91c0c0c7d6376295ba0f55e480b3dbe8124ca5f91cba12c05060271c6d649f497899fe24b02000f2000be000fe000b03db1eeb38dd9ed071b9201d90fe3473842b65864b340efa28bd9a0c8a2933860402563384b298874f524b01874206f7f49302fb4392010689a2a70b53b058f32402b39340ee6dbddc7b2e480407f4a3f9ab3cdd3e71c03b9b14546433dc0091e4818c22411005df4f7df0c0492a1b567d1a0a8d31e480a0c0800408002a80040800273387416d495fe2b1316480700eceb7a8c1954ed79cd005e36f05581036a4eeee580962191dc39b8140cee4900f0c88ec348bd8a63c86581c6b4b4e470aa026ec036c3ed7c8f6021b7f6281c48d78460f12f99170c05720da3258b8fbd7908e01fb2fed33ce39e37f040d785d267eb9b06d1fa28007106939adcd142241004afa9a9c4e46ebbd18a0075f56e1232910c8b04050602edaf6b19e8cd8193c3020010200092000fa0008700647ec25667a95e1a381f543554cf77450f4cec9005b185f107f37ce4ffd9201a74cf4038c82f2a029cb002f6eec7a53bec59698a001ad657c88e40ed52c300bff61ba72020bccf2e38021a8dc924f4e87f8545009b482fbd6b3c543ca181dd1d619ebe514c4afc0d601ca0dc19a2fb5e818a372a4410ab726d82ecd02df34e565567105f7a00cc0985c5bea944870c7032e93b544977cb8d7a04001ec000fc001dc000e1f034fabec18d5a33fef3404a4705fd2798d3a3dfd96024880aec944a084f6c3011b5e78d3598261902d92017dadae166793ebc0ac70365475e8cc18eed4b663800c1db16a8423a275931c0214368a3c7743785538e021b910f2d119a88af4037bc0fdd9d0809e1de28061f8e99c547444f5c100db4049e036e8d5b7a01cd7a4223179f15ebf00a1efde50125e549a4699a0170c38e5c5f1c89ed040384b6a1564a586c429e480935bfe9c6abcc2dc0576b7d36c7877bfeb164802a2dff7503f7618efc080039800228001d8000f8000c8000a8000e8000b (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 46738071576) (instOfNatNat (nat_lit 46738071576))) (@OfNat.ofNat Nat (nat_lit 48781631217) (instOfNatNat (nat_lit 48781631217))) (@OfNat.ofNat Nat (nat_lit 999657151819560159807018098240037636438599797321188279547972742672209430003157052095162812926171971946011090386778281342412827631435940572858808560372334397672431764691451610374351055182082090778539363495121354213864228208954198856165407788631715351240872614911884201590297269465372029932468292242573285532505349177168888628796108745440244801355380331532343760679821923119890063897171196604221703317648428770672212495542744927156500430202186662672491457398858537997679688961844151894095136883149753565206853021709929034135263687995095932779198594357002402572354682828980505065360571847526684961920680656043988794421238658230145183583927880568959396172807821743125003861253539610949106303040457221702177470835220765683117840346446633551451574155766639525145771942495054204640458119538318094738474281531742699324356360451828774058846853066642139097755648539784817385600179505520133762610747169948185643640297282925792917216272196145792322508366157951304921116207331408934371416261912943862763973427060318312728640544762590976340917036697743864035793823037884260078125381493446957852061356720657221388217128828468680728016603182402351548999033544783343007354922649041454717533605218724110093766431799835431504189169436499613672740405294134594137599352239449752824205095244906577748714309282692234652232427463176472709076583205263579565237359433028899176774162863856057150550319690776853679216779967486160010853714034731044921896087548243888765830032205799850296837886458938273599932663703161124086340341047163395095277511877921541224244323675337234076398635952068392329614834969677862821136567690951404515342261410387208940400868988612151352226722509488547855781638103988452930706631247942247631058347027097463595955508583959454133639563841645856325626583573990354782591935482625268429920046995910811967500772896604796359761753565800311784662488842505423331342693849168669411787709251689347782306560923946685882556250207183566615240610955001807987548166601651658204588409072828527058808898573613524489423726663411477013733275180029372281120209022431803937372660029988975292279166051802048368581503874438865203129000874846903587281169029460326780915997441539579005109314344204049778946369472264210706943227158618058936060758590424108161909921117835256591942610221597858417709846816628188732523174158019347142977023115275) (instOfNatNat (nat_lit 999657151819560159807018098240037636438599797321188279547972742672209430003157052095162812926171971946011090386778281342412827631435940572858808560372334397672431764691451610374351055182082090778539363495121354213864228208954198856165407788631715351240872614911884201590297269465372029932468292242573285532505349177168888628796108745440244801355380331532343760679821923119890063897171196604221703317648428770672212495542744927156500430202186662672491457398858537997679688961844151894095136883149753565206853021709929034135263687995095932779198594357002402572354682828980505065360571847526684961920680656043988794421238658230145183583927880568959396172807821743125003861253539610949106303040457221702177470835220765683117840346446633551451574155766639525145771942495054204640458119538318094738474281531742699324356360451828774058846853066642139097755648539784817385600179505520133762610747169948185643640297282925792917216272196145792322508366157951304921116207331408934371416261912943862763973427060318312728640544762590976340917036697743864035793823037884260078125381493446957852061356720657221388217128828468680728016603182402351548999033544783343007354922649041454717533605218724110093766431799835431504189169436499613672740405294134594137599352239449752824205095244906577748714309282692234652232427463176472709076583205263579565237359433028899176774162863856057150550319690776853679216779967486160010853714034731044921896087548243888765830032205799850296837886458938273599932663703161124086340341047163395095277511877921541224244323675337234076398635952068392329614834969677862821136567690951404515342261410387208940400868988612151352226722509488547855781638103988452930706631247942247631058347027097463595955508583959454133639563841645856325626583573990354782591935482625268429920046995910811967500772896604796359761753565800311784662488842505423331342693849168669411787709251689347782306560923946685882556250207183566615240610955001807987548166601651658204588409072828527058808898573613524489423726663411477013733275180029372281120209022431803937372660029988975292279166051802048368581503874438865203129000874846903587281169029460326780915997441539579005109314344204049778946369472264210706943227158618058936060758590424108161909921117835256591942610221597858417709846816628188732523174158019347142977023115275)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece745_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece745_q852_oai
