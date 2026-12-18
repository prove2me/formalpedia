-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece279_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:34:42.892352+00:00
-- url     : https://prove2.me/submissions/a0aca3a1-1d42-4fdf-9968-17d6e2db7df5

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
private theorem piece279_q852_oai : Chunk 7706370637 7706935940 :=
  certify 0x76b051609a2a38a79fe380869d1773df63f5412f1c0c2d390dd293ee8a2f98e0433c364aea85954ca13240c8e8ad34693b2a59038e06767038947e8aba98c30175de2e3b4f627e05f8a0694036eb6a88cdad9f140cce6f8eb2be9aea4e18e04ff234e429b8d5016b140610e2b1bbb3927a8b8605f90395d5b9a903bb033c43277453ec4cd7a065505f6ece177f6b7c302abd3a616a1c920bd463812233309f788ca762f0c0d6423b02521d5a51e628180a418112c98d99ab0c0818a402b7240099fe081516c353faedc547ffc50302db6c20c0727edd8072cd5df499d4a6b2fc09cd5bae3b309381238606ac85906bc21c165b0402606f16a924a35a8171898e3bf52c33dbd002adec7eb7c65adb5f8093e157a589243462fc0b4a20ce524e75e55e80302fe3cbea60130bd0203baa9965aeb0697a059aae756a5a122189aecb02d37c4491c07bcf72055d634ba3b6ec903d97240d4f612b811a239b760633df4cf51ed8f77bf00ef2fd05d2ce5f17205636a61b540a4affbf03844cd517b5a71d57a051c3f7968aa6d8bd013240970c849146c44da8160726b1daa77d6d9f6c902a559962b7f70ec5d81d0970df6d92fbb6ec06101a23c78ec458480041bae04b20156a07e8ded3eb70ca51497a3f85c81e5269e9f398f06e1107cd0187e4c224fd7b44bd5cb3a206826aeb73b5e7db6f309d82b6ea69ab68c6a658182c03e32cfc4a5eec101814f92818d8ecfa970afa205fa9d214bc6212b6ea438dd7cdd8de868c4f920308ba9d207b099522406f4403d21f280efdfd65cf1aaea81dff91bcebc30192f7f4136ab12903bae581cddaaad9cc62b0df745c97a772c6cae6f8a05f897ea65075bc26d03eafd7c7685c10e559b045c21db4b59dc9f82ea03bfb5a04b440b6afa5f71425673e0c0f0605c720fa89470483d86c7034ca5baf51678f7b7a05895c3c01a0d2afa52c281fdbceccc63a53aaa6188d5038d8b7ceeba25adf5cbd1834d102b3a34d5539557b641d62a89b0dea0fb8bcd0333cdd2555e4e6171820604aefa718ec917ac0db775625ceea6179ad01a2900742c5a603cf4de536ba026bd302b3635dd03483ab71e6102f919ef2c66324b7fcf02dad489f7bd585f46857fa3cecd3b451d57eb9b0394da980d7338a75881b8cc0cda206c4f58546af09ab6f6aeb329eb77a8c3788c21cd6df6a6d54d6d2ab2df7c0f59ad9e43a5743da596284757ceb81850dfdea8c0f63b8f8537f732594ba76a052a3e3cae1e877ae40ac7672c29c1abad57e045e042150dab70ebb02b727127ea02981ef36381755112164ed6062ec014a567691b96a76e05cbc18f619a219b7014f6c012ed33d305d816a3b77b16b0b1e3f77c902e464e774cb4aa6b7a01dcaab6da984a3a7fb324008888e921867175c819c26ae3374d66cc03d4e75f4511d67dc8099a24ce0f053ccc096019567af9eedf7f86060b1e20ab404412af4024b0ed4548ca8f8dc01960663bfdb28c932292f40cf935a86a16d8e577e0181d91ec8d6f62fbb00ea8055787e1eaa9df80d2df32f52899cadafc07b7e550fe9d8bc597f8e03a7a498b7d26a4a3bf006684badb52244a86399206d5dce7afd91026e40cabf4afa117ba57d7e024a3f096fc3113b6f40597e87fa4cb70f376064fca7eb867e62687040e1cb6d3d250d4c6e58604414f8deaf846252b04067640215539b06ed6080db6b5b62ebced08ec1033b9a3de82cfab2b5f811a3a5645df88ab22fc07e4495e51554a955e801356c1d8cc8e61fbd01d57dcaca930a7f2b6180da9bc2f285fc33c2c1030180f4820cf74f8d8812f0c0ee23c32d912fe52de819a45893ace6bc2ecc10254cb3c97420b0857a07ab21eac8a6b80fe3040fba8ea8e491f4cc77e019761831b88d47e7f0409b1d97b15b69801f60803fe015e2d22e6600c102f7c1b9edfe57b1e38206f756d8516774108bf02586d6a6a852e0abe6180a26556a14941663a30c0abc186aedd8a3d7b7e03910a747a2111b627040800977ffe7800c1800b07fff17ffee80002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7706370637) (instOfNatNat (nat_lit 7706370637))) (@OfNat.ofNat Nat (nat_lit 7706935940) (instOfNatNat (nat_lit 7706935940))) (@OfNat.ofNat Nat (nat_lit 1942132922530482873393117970229079979130052374938795703380558358497031692850884205189408836197240876248885387649299900896687667293294583336110037019732872522853660266013730386623828065362861927144855480936425128802681607539538963647490636286624975032938806312530166653808436394637757761361041724415600873241303989779413634979586441107256351809507953107874324721324038692622509195808174338103372438746948077790265909436858253280768731518577988474246293425582386733600804235357484306890979142784425480224324281078990646984169282984995268266801726704665994569969435167771621072207649793707803848921218834808851428588651764583353047629796542170708402662694621970468640947821485349592898040690721907290650958403870215948224756562716462750935040884330493541722181662165931839501241871085834601101745589366520887072611365277689990949290888936943524359114722150351365975758819396394841479452150419671178654379990816667978998653056148349964144412107560149283859998579936578488133504504535632397864726603370592757572132414167418859576016593780611085062785962423966191225766372312890069942714701698894220976583897567182789232888066445009704859059310049932298178480261458606706903235358386527885427562027505696952101822210120657109033472126349297249024771278801626382519035989784389337928921459762395603460762941198016155564199931348186872813375641390899932461332138716780702929728385354047655886022823224863509146042220396211984410226989421933982348080005931636954130004031717285390718548682722655286153562693058091634784503525681735945576454166786834173714666922906869139416047195863573393725660945111697842434204001714510336085981450612092103507180905558761427849504634730409726114905869254074390213778333673337901466644258547786631565066993890016786702160416152443518349380895657024490523699338329890466642230195209842022884319029131793234336511193670603270726679333067758953076345474736662457190802477641852995400982033569453445287963114261961685892615344486792521390812961195214241182556729566225240869033885733209798980742876671142702536996465401852378719123823922882071428392402353254123554686140016801875089824220750731378389587105590437342506478680894613989225440608073476851468532384988156729554495701727218001818959838150412307398652305571394677797111592506713558910745441587870765022064313428942343267150351096465941426984315497928246830017699698144136927070467355554076040169040958462256747103768085557800098777483804952739269360824981358943333489615530218393974632181733710726441893925021951177227973753483684318817414627942273460935128288602131041912765685704890591700477346266447501462244121802533774977243353214027007912084306817455696093099060014412720983035963241671845157692385943482372406960914242632575643117004862404942416679271659147921104996857380115645712842454405623150769540670719364487094035166288369504104399183654768505674238814637116066342181803957483572013634763108288060447625127726476392489093427876042041737310543964964125280969663480882091389280046028973292034251410965264150044922173625413878034446832742446825999050723681169101824441871335132642646847402118209311509386571516238837830848049302129725612519313454503849777248480919469655652461754593545826412399812924873248865602019162366014315715335885968459572678500200545437709977539998530250192089793516018487140636432654997357975570672461091160781147353797387447678500051881424916814716298120434811647252264161411106525794157834054689573773603282005846036408342492080702574882349710129490424643467240060652780371152534880480524763137) (instOfNatNat (nat_lit 1942132922530482873393117970229079979130052374938795703380558358497031692850884205189408836197240876248885387649299900896687667293294583336110037019732872522853660266013730386623828065362861927144855480936425128802681607539538963647490636286624975032938806312530166653808436394637757761361041724415600873241303989779413634979586441107256351809507953107874324721324038692622509195808174338103372438746948077790265909436858253280768731518577988474246293425582386733600804235357484306890979142784425480224324281078990646984169282984995268266801726704665994569969435167771621072207649793707803848921218834808851428588651764583353047629796542170708402662694621970468640947821485349592898040690721907290650958403870215948224756562716462750935040884330493541722181662165931839501241871085834601101745589366520887072611365277689990949290888936943524359114722150351365975758819396394841479452150419671178654379990816667978998653056148349964144412107560149283859998579936578488133504504535632397864726603370592757572132414167418859576016593780611085062785962423966191225766372312890069942714701698894220976583897567182789232888066445009704859059310049932298178480261458606706903235358386527885427562027505696952101822210120657109033472126349297249024771278801626382519035989784389337928921459762395603460762941198016155564199931348186872813375641390899932461332138716780702929728385354047655886022823224863509146042220396211984410226989421933982348080005931636954130004031717285390718548682722655286153562693058091634784503525681735945576454166786834173714666922906869139416047195863573393725660945111697842434204001714510336085981450612092103507180905558761427849504634730409726114905869254074390213778333673337901466644258547786631565066993890016786702160416152443518349380895657024490523699338329890466642230195209842022884319029131793234336511193670603270726679333067758953076345474736662457190802477641852995400982033569453445287963114261961685892615344486792521390812961195214241182556729566225240869033885733209798980742876671142702536996465401852378719123823922882071428392402353254123554686140016801875089824220750731378389587105590437342506478680894613989225440608073476851468532384988156729554495701727218001818959838150412307398652305571394677797111592506713558910745441587870765022064313428942343267150351096465941426984315497928246830017699698144136927070467355554076040169040958462256747103768085557800098777483804952739269360824981358943333489615530218393974632181733710726441893925021951177227973753483684318817414627942273460935128288602131041912765685704890591700477346266447501462244121802533774977243353214027007912084306817455696093099060014412720983035963241671845157692385943482372406960914242632575643117004862404942416679271659147921104996857380115645712842454405623150769540670719364487094035166288369504104399183654768505674238814637116066342181803957483572013634763108288060447625127726476392489093427876042041737310543964964125280969663480882091389280046028973292034251410965264150044922173625413878034446832742446825999050723681169101824441871335132642646847402118209311509386571516238837830848049302129725612519313454503849777248480919469655652461754593545826412399812924873248865602019162366014315715335885968459572678500200545437709977539998530250192089793516018487140636432654997357975570672461091160781147353797387447678500051881424916814716298120434811647252264161411106525794157834054689573773603282005846036408342492080702574882349710129490424643467240060652780371152534880480524763137)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece279_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece279_q852_oai
