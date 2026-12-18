-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece462_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:41:22.641878+00:00
-- url     : https://prove2.me/submissions/6a439f1b-4e57-4915-ade0-ea8b2487f34b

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
private theorem piece462_q852_oai : Chunk 19120189664 19126176784 :=
  certify 0xe86bcb4d2ea46c7c2a4701f4d371981acb7b8f01658042a6e4bc223890ecb11c02af02ce1ba65c8ea16e48053f581d8549dba0754500135b90a4457404f302381daeb28a77234848624501cca9d4a5c383a692a8a0025dfbd9b69554e8443002daf3aabca030dcfe8a04727f2eaed81b4d63f02fddfcabff58971c1f81fa9b44e5356fb27ac100c5d47c1dcc7091dd8207330b4d4bb540a3cbf010751661eaf75d31d80356a32ad99764bebd0338577e15aa82b0e0e092062af703f0e749b4dbb140fcaf37467579356760713313882b0369cb82470141d85afff6f3631d8068d1e775aaf61c514d1c03ca390c7dbaa6f4fdbb7da2c8199570d980998fb0ebe24643792538b18111fece96c81018f62d8fbe50638f94180a0c01053eea60ecb8ca8ee966804767f7f4c4aa2e536bd6f4c0e6c7342f16cd35a798a8d722c88ff157d2612c017bb6b5d0dbaae416439142c807742cb576df3834f089ae05b14e89d67ba6380603f5d568eb853500991b847190562b58c8a0093b33bd87c6dff63f003d152aecba519c71fc0692b807a6d2a9030a8bbf02600aba58f3001d288e01d3e56c08ff50df83f00a8c7aa1e1b2c9d9dd086a980702fc3e5e7f1b0e496903935359c77de2181e134cba4b7e612c3d020013a0001db205b2c217f3812ddb92043e9654928f8f599a7140e0803ec1657145487e01ca52a75de1898eafc300d0dd922e1c0323f006380647a1222f907cb5e40fcd00f705ec99b078369bc0029c00034dcd31e0822c4bb2a9b2407a96f4d5be33abd707a480a21f13d17b7d6e3a24502ca7a1d89f51296388238013b384784e9c22bbbc5007fdd9783f02ee13b218074e966dce737c923d0022d9caf9b0487d72032e11d77979ea856bf64b00aeb5d0ff3a9ba071f81a00573134b940c6ec0674b273d9cc934511c8e07d11eefb3a992f01f727a5e3e13b05322180791f11592869e8a1bd7b3c0c7c8030f43888f197e0694a752fb19fd6ea897240364e1b68543aa2697e01afbb36a92f58d71e33bb754090fb9b901e6bf5a72bf706ca1face6bb64100846e1e755b632e1721803e0e57936eab244a3f593c0594c0e9fa314710f846cd4cb23026ab0c05624c53b942949a07e008ae93d3ce3298c63189bcd7025c606b47c071169d8cd9e54a7ca66abe684ecf018d46b31d0d51abbce9cf7e89259cd536b3400d0186e35f267aa4d21a62a8168af2b665d3570eebf17ded15e9ca5ddf034db22a818d0108443bb85b4de0014e000160d95da4379c2359e98a0097c062d17567f23565240ab9f7da2fe2d2183ff8e01361a08690e32b0772b2405869fe2feaf6297bfb8e0543e83763e449afe451403ccf6960466a044fe081afa2ce95db1ef93902761454d7098ca6768200be6d7f601697737bf01992a215a96f654f5a9920129dbdc9d9d20fee40b2100004b6bb06ed362805c54c140fabfaad7d40d3c039311d6fb0ed79275ce28aa806d5232d1850f93b8f00b7bc9e7e4a07dd45592018de13077b6b1b3563013404fc09471713cf65d1b5781062627d02ad3140216a340f8e4dbe05ab90a3cb60734949fe13207bce3ee94679d566653c3578ae68066a149a01bc3cba44c5002e69c3918db1409a6e9a780db5b9b69599feb4fce3892b1453422d576bc56980709fb090d9eab8138180ffc0c9eb2cf766680709fb090d9eab08005280004800518004d800088000280003800018000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 19120189664) (instOfNatNat (nat_lit 19120189664))) (@OfNat.ofNat Nat (nat_lit 19126176784) (instOfNatNat (nat_lit 19126176784))) (@OfNat.ofNat Nat (nat_lit 893043519546827716732560381647844222831904293317422371423813820581485720958408685898239083330885601423060248835798448684616974261648136470090922490445796103421636387211328642470209882331938684585058193772948315215747650911920024252840901690794789245455425398297249041929254203682621394477339947443860923308912201342321812645746481269177258355795549254530434692403716827568199360376876038297103045466732668056495988168701835681092347450002501237051529916855988129694322152494832456148475216503672591048828214476896746321890917756120037062659598216169697907895247060370609551917052849557986798192823297329586152336900752948147204959309776621533913956066592631172314972560434249330493995080677934743866547042941097946008992305962629627155897667790400535565169842702139433108027122480322635436396477690672583594006640013006506302490943438162726140664846737605635879502254298214957675580982143448203930632352977638157403483407890137063454168419683897367522577594954681614609030784808736448645458661539781104798317792797157740999224442810364465569091712938557998184069401765865774410769464099843937564061335936048409970205549736961557393459438710230342408238988750521200418101495348471798015426291001288282501772087960601226422500503184846674170242205361339478472755951794530805849147495964671982044462076518915484581087809137621426639187313801677173985547088728420229801790217173506588105675030308588287939635935595876684921850938808372667477528500684880991141536254470682501966837062252983029218961665440136331982786157600873072538809088891809768493282529223249754790487257567029111593132539766260170199227160427397023121096330226263822934451214577151154578506898206990427434474883565548130488434777056363738190814014098120465958577797851144432592426084744772190380103511088712601655195382039768040879485405661692521687170185065689951411673900792989984780890863907104804948375370106527415434844301822043689365617793971573484656549109244017570067039711232383744387620733336433233461701738703543802371222668487287642798053588413814428497609416489696322446495638726122104766452686570450829905509201011390032648478059532033220322862779961842814501754705342553496046066094752307676457008680094049486746522926469423040827051582685108767294819425211306937779721936290253957079144433924269181969094578585176655713222571613223791418120633329142287105721747916825415622196570698460825833896015573859094874748449485469792603058029866144109826039788857153477112815266548237186514360347678564378909715743338169303582579279488245571496053268328092622793720166995780584623370848346568863584106854269098348642918596035660770143647565547053486060151078493641419575659871143694884098020626894271013675863978807394203718461369513510841452501300779705254947547920820191978391836670719170458109867048517347990286704430129497370934545224648978310419992597503396571683148190871740912753265500346151051455872863572159558976958830479323898321024429516438944890604330618611179898436430188533254819941280382980) (instOfNatNat (nat_lit 893043519546827716732560381647844222831904293317422371423813820581485720958408685898239083330885601423060248835798448684616974261648136470090922490445796103421636387211328642470209882331938684585058193772948315215747650911920024252840901690794789245455425398297249041929254203682621394477339947443860923308912201342321812645746481269177258355795549254530434692403716827568199360376876038297103045466732668056495988168701835681092347450002501237051529916855988129694322152494832456148475216503672591048828214476896746321890917756120037062659598216169697907895247060370609551917052849557986798192823297329586152336900752948147204959309776621533913956066592631172314972560434249330493995080677934743866547042941097946008992305962629627155897667790400535565169842702139433108027122480322635436396477690672583594006640013006506302490943438162726140664846737605635879502254298214957675580982143448203930632352977638157403483407890137063454168419683897367522577594954681614609030784808736448645458661539781104798317792797157740999224442810364465569091712938557998184069401765865774410769464099843937564061335936048409970205549736961557393459438710230342408238988750521200418101495348471798015426291001288282501772087960601226422500503184846674170242205361339478472755951794530805849147495964671982044462076518915484581087809137621426639187313801677173985547088728420229801790217173506588105675030308588287939635935595876684921850938808372667477528500684880991141536254470682501966837062252983029218961665440136331982786157600873072538809088891809768493282529223249754790487257567029111593132539766260170199227160427397023121096330226263822934451214577151154578506898206990427434474883565548130488434777056363738190814014098120465958577797851144432592426084744772190380103511088712601655195382039768040879485405661692521687170185065689951411673900792989984780890863907104804948375370106527415434844301822043689365617793971573484656549109244017570067039711232383744387620733336433233461701738703543802371222668487287642798053588413814428497609416489696322446495638726122104766452686570450829905509201011390032648478059532033220322862779961842814501754705342553496046066094752307676457008680094049486746522926469423040827051582685108767294819425211306937779721936290253957079144433924269181969094578585176655713222571613223791418120633329142287105721747916825415622196570698460825833896015573859094874748449485469792603058029866144109826039788857153477112815266548237186514360347678564378909715743338169303582579279488245571496053268328092622793720166995780584623370848346568863584106854269098348642918596035660770143647565547053486060151078493641419575659871143694884098020626894271013675863978807394203718461369513510841452501300779705254947547920820191978391836670719170458109867048517347990286704430129497370934545224648978310419992597503396571683148190871740912753265500346151051455872863572159558976958830479323898321024429516438944890604330618611179898436430188533254819941280382980)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece462_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece462_q852_oai
