-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece863_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:55:14.84616+00:00
-- url     : https://prove2.me/submissions/1a9d95ee-4af9-4353-b4d5-daae53cdb67d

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
private theorem piece863_q852_oai : Chunk 69960238012 70084115568 :=
  certify 0x55ab8acebcbf0557d82013b1af4e8091497ebf0200039ffffa0004dfffef22018196a1e3dd97ae6580a3657b975f3da94ff0c0b9c3fef52e2c15e6d98e017d659ebb16a0a4ad9c70200045fffe20003dfffd72570eadf076c8685de3801d12894a0b11f126231c0229684f6a1d6eb78cd8e0035f9c79964131436714b0200035fffca00031fffbe0002dfffb60002e0000e000da000b153c91f48c0bee16ce8a01aa5584cbe4f1dc5c794b033a87737b677728291a9201a1b8e17a2a1a548c724b005b4a2829ee578f459492012020a6474de5dcf3052408003780029c77ddb54821a59bcdd8e015af4f11f816bbcc4332400d810427bc0e9e35f964807e4857f89022ef2fb0c06664ce473648042e962810006f0004c21a450658b2344d81392c08b8637641cccb44c6524804b9d7a52c19ee08334500242f2b7d708416510a381376f085bf0fd8c71a11c03a809b8e413a2dc31964810006d00049d77f07c111ce46d9654900ec03c12d02e65620939207eb60c107ee35f364c300041acd265a30f8d3f8a01b122a93ae5a15f7a43030a255b9f1073985df810006b000423070ab77b4db16a2014900e0a7800cd6d6415908a01edfd06504414d33331cb036bf568ace0232645929202ab62ea30ca9e3ba8f140aaf58369f849af2120806a908bbb19d04c8f4100f2f9ca0f7b390269a181ef1387b4eac10c13d0052ac33ee90e9256a88a040019c000f1b5d21f4a17e4b426d9d3406af35c6cb85edeb37e01449104d0323cebe47c7004242855db09111c2af920186db14f3d39f6668b324010236c1ebb2de826728e0060ced3ee240292e5c302000c600070954ae7eeb56383de7b2581522b01c6b8344bdef31c0b637d12d9c80366e4c8e00bd2f33477dc088387c700093dd1d1303dd33da181815ae974d24c2283154900eef467d3a6f2adae88a01c18c7ef072029c85c300061c281f4efca6f9f810005f0003203d0fda9aacdb05edb1c00d22f92b3d5a2ef5b48e01bfeba7b5a371269acc702000b20005b67ceb748b39871d4012580517b33f9db16c3465f12c0d59efc05559d1bc8286043269ceef8a4e8506430007e9449b89a6a6f48203df9907d1a8f715a6914021dc0c9ae41c778118602e4db4813030f8f004302000aa00051f60fcce24843ee89d8a00342ac8065c4fe7a3f14080027800113a50913c66b20dc86ac96001f295147c9703b7f11cb02c25a74ecaf0638d196380ce3603b0fb343dd3f0c01146007988cc482807e48008962df36c9e27d6991c023defd2924d7d1667e01f0c9b6679f7cd2bb007117fae09f40ffe148a01e4c0eb1a4a081076b140800258000e3891b35346a00c8fd38e07f0febe89e87d73f311403880fdeddcbdbacff25960134b5e96ac9dd223b023c3bf615c393d9f348a00f85d8db4ac74b4b02c700ca58ba36c40ba5b81000450001846d735c358784c2cfc0be83bd862f957521e82481981879416094efd5ffc9035e750effa78698dd8081c67f133d788a0e491c08001f800198001b8000c800128000f8001380011 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 69960238012) (instOfNatNat (nat_lit 69960238012))) (@OfNat.ofNat Nat (nat_lit 70084115568) (instOfNatNat (nat_lit 70084115568))) (@OfNat.ofNat Nat (nat_lit 7152713124850012522956464392738784244016924314755754755295056935483610651051295519571864195815528687736728454227780760397035801682823548730814273232126540790770554945213109845874805838355215624622133543819196301020741965318308690765687546935551966527444679719953053170564802911949955187460315718144492437043475695487270263511076739427326197136322589104755595064890045161100475181560081078199259087626195286230145782200869383317650019512604409861606795087367035457615147512773951603034256960317719465852618348913282245854438617642724198369975377887397284636240271746686974113758825173082416326278866707024702299697145988117321894751992483741268205747602400598072332161480315551643012889730111952708010880704105473097901523582977331687561334028145082809020687155641344416790817758550930944728060215085745372089295621432435547836996263270805462358729302089734577446957697562354974316368473881494810695702545315983684653486132699766142516538580718869007360294645678248873191949178904599487470803029624843041533788332755078297001178336411142968317436092612034166423072010604157513107579381703594457618653440728215552999525980634510621099905355746163466396440868630864823606372289327133965130975383307102086457546544717836513225974052908270085089021219900668611086677190060996878621418592645471765154400892776342264885541043346562995436612661199855443210398252588577750733045393821708428202487489993587580639594572964366967250234468057184301355215296393883646368537365621499193188056998575099348887418254613860793049454038231084495100203998355704066727228042357747489540121621694356671841031922379036578507032965846690216271659343205256863106889242826775405784634955192022553858854887030073656694841848323714434874167009414335181211485433541822784195356692284416511648037785446640057642193424080672080280008927884403096074697176369628383438324632270580319933695846203619955320347128806297994748168608338154626559488802239270518226677124915263714646461662991640402422990862748476055798317911712761274369618048782181733536220610499106349970292565837625700962833678942473654627320373060628163687094131200450679277768774280485017773830744754702359321828684438437725252672484411953882808207795308477520386073576201318457878861317658076782001719946413399320820157227751169562070943671448424969500432446302898876772649949395943248289698828661841417946880694334333124224403380058800132941616840225591967017700104269041708879629517432962524782708883203639070536225047935397235518795464269165119271734897329144570618150295332060864317255001795897339896231954469084341923029083417510680735649045866076881280219613824925908404650279521442551948350948639689200823626832888843634411569169) (instOfNatNat (nat_lit 7152713124850012522956464392738784244016924314755754755295056935483610651051295519571864195815528687736728454227780760397035801682823548730814273232126540790770554945213109845874805838355215624622133543819196301020741965318308690765687546935551966527444679719953053170564802911949955187460315718144492437043475695487270263511076739427326197136322589104755595064890045161100475181560081078199259087626195286230145782200869383317650019512604409861606795087367035457615147512773951603034256960317719465852618348913282245854438617642724198369975377887397284636240271746686974113758825173082416326278866707024702299697145988117321894751992483741268205747602400598072332161480315551643012889730111952708010880704105473097901523582977331687561334028145082809020687155641344416790817758550930944728060215085745372089295621432435547836996263270805462358729302089734577446957697562354974316368473881494810695702545315983684653486132699766142516538580718869007360294645678248873191949178904599487470803029624843041533788332755078297001178336411142968317436092612034166423072010604157513107579381703594457618653440728215552999525980634510621099905355746163466396440868630864823606372289327133965130975383307102086457546544717836513225974052908270085089021219900668611086677190060996878621418592645471765154400892776342264885541043346562995436612661199855443210398252588577750733045393821708428202487489993587580639594572964366967250234468057184301355215296393883646368537365621499193188056998575099348887418254613860793049454038231084495100203998355704066727228042357747489540121621694356671841031922379036578507032965846690216271659343205256863106889242826775405784634955192022553858854887030073656694841848323714434874167009414335181211485433541822784195356692284416511648037785446640057642193424080672080280008927884403096074697176369628383438324632270580319933695846203619955320347128806297994748168608338154626559488802239270518226677124915263714646461662991640402422990862748476055798317911712761274369618048782181733536220610499106349970292565837625700962833678942473654627320373060628163687094131200450679277768774280485017773830744754702359321828684438437725252672484411953882808207795308477520386073576201318457878861317658076782001719946413399320820157227751169562070943671448424969500432446302898876772649949395943248289698828661841417946880694334333124224403380058800132941616840225591967017700104269041708879629517432962524782708883203639070536225047935397235518795464269165119271734897329144570618150295332060864317255001795897339896231954469084341923029083417510680735649045866076881280219613824925908404650279521442551948350948639689200823626832888843634411569169)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece863_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece863_q852_oai
