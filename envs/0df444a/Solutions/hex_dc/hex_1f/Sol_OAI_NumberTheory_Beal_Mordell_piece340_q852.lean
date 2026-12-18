-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece340_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:36:59.544483+00:00
-- url     : https://prove2.me/submissions/5a31f42d-0ec0-42b6-9e37-cfc907fae69a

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
private theorem piece340_q852_oai : Chunk 11466570244 11468279240 :=
  certify 0x196ed46834228794de80d83319ef8e0bd77c410387120d1ef45c5750ef9201c170d0bdc6de5093f0098fb150d423773f4be381bd54dfcdb266cc4bd0239d44f9fbac9381f7b9200bc7c7601df93b33b71404a79c162db1c2430e074bc6c8094a0fbc5144ebbf38532d696eec9f1c80499c7b8b9ffb33b94e1ea35c039bf402c5ccdc5575f1b4e74b6f014b0bc54300de0a4d8afdea6240076526b80a7bae9b867bc90dbd352d9b2bf317783fb8766807ae7965b004e08b1f0c02942ec9e63fc20d32c6cd1ae00e8bac320d6a6db6f1a1627d1239f9bdcbb4a5807652b0e9c5a40d2afc02dc15c898ac5aefe0ee48070a4d3a2da54ccc03f0a0e34f0b41e72418e01495463d8869eb2ea8f9f440fad4309eb7b3d86badd95f398d532a796e1cd03c9daeb001d1015e2e1803fe83c613d92a1147f32c01ff9178751975db0a459c5e8eb9000731c7016ba963cce7770db7a007a6a29883f905069e1d6d303a3bb2d1a19759e0852006f4f8b8efe94acb017d215c137b159900bc329bf78c5fd8b11402a544fbf0bb35fe47e0136f27c31272cd5540651d30234c8904cc5f4369d1ba0a657f18f58692e8f3d300edf640726951a90154d21b535e71943f2401380c504e3c9e8b61860122f4b9ae72f73a491351d30362f88768ec475970102ceeb4da1c468cafc901677475d01151992c0ba6052cd8afff1ddb44066cd1d8f284c465ad8607d8ec22e2685fb0e403154069d4cbbf3ee9c26680595af5013d8abb22a122e5f66a53b707e00af5bba25326b4d6b4295dde866a845111a20163909b9f434c8918c300b1c84dcfa1a6448c618034d4599a4657a666fc02fbb73610a350448c9eb5dae019bd7f77b502b3d506019bd7f77b502b3b506019bd7f77b502b2f50601e6f793ea8a6a54181230ba5baa08d41805bb16a987e000f200005c02f3c28fa1dc20164e5810714cc25dd7e5e8d2ed2c0a6ce23163c371ff2dd8e03686c3ff2f714377baf4b019b9c279f4a2db7eded65805d7f75043508e062891c0e17fef1ff1a26a66662807b745d57edd16e240f1c0bc3d2983297a8b7818605eb366fb7db9cd7f0430219e3579bb9dee9df218089f29c6eac5bedabd03701f7cb5ceba5ca438a01b44b0b68b1ec513b018f47a0055c9ef83275c9a01c1699096269fba7bf02b1bc05f99c77e6036f920448351a5662032f55f32406269ffad106faf9de80642d584d5b4530eec0e3a711afc07fa51c18601764e66ad4ae6c26f87ba3d703b3e6750646d99d71fb87b4a20b291342cc28f3403254a5ef965bea2e20812a4cec3fe89864f231c9004af7536473f384e90208e981ac769051b1476cb9a6da3158696ffed998601353591c50d5e08b2862edd70269b2550d8dfb61f199746af47a1b1440e81340e59b6655bb9f5da9cb3e3d9a874b664a34700fe4fc76ebe198201f803e5a58fc741bdfc116e11dd900fb7fd67f16b0d69e9d18fcc5bbc47c0cdab8cf03fde619de049569d66495689a041226e7d2c03036d586ac1a3bd08c86dcfb6030e4d8337cd2c5f3af8d71272f39442805b1982baa0580d34a27281ec381bdd4ecdff15418fb35d9e02af9c4410cb7f7fd9047019bb885943d1e4572007eadb5812761433f4dddd3019bb885943d1e4571d9f9e491e3ecbf8ae645cb02f8aecd502ea161a1f9e491e3ecbf8ae645cb00f9a0b6ee55555c4e99d4258badd36b410019c26a4a4147c9e7abfc41d96767d9240cae699f60dced745662806939635e1e15ed8b51122bd902c31281960ac59371f0d6a27060d1bfa45f0ee1957009d1cd359ec57f69c0b92d6f82107d558072cb000974f379ad955a3fa2ff48f203c70afc07eb95cf1c524e7af387266f4d4ec7d8163135d006f95485f7c5085b7e55fbea987e0020a00002c3b4e0c49b8d223a7592014ac76ec194b36b990c7031f89329cb13f1a8067e5819aed215e9a7658fc17c902af9bd0ccd12dc97e61808829e3dded2966ff02f2c08008180073800037ffff80002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11466570244) (instOfNatNat (nat_lit 11466570244))) (@OfNat.ofNat Nat (nat_lit 11468279240) (instOfNatNat (nat_lit 11468279240))) (@OfNat.ofNat Nat (nat_lit 313087923761608803436765481972358871860248790415443850446915425703595707452226330720250984253080193620404687183576189348951865514133483174110234808745618138059376362792565011416873543529967652678169201586626665417303424973642998665076862848579221051053436612570356513400503712973666827138345190181692978232129171784800414336313879961285018809624342037448623491143593670510224759468395269398788504838124862165172245196713510559922015394255396266346378741112117470419089381158735931222085610622703383572091422106658979662902479551626187499901929511015764263791665756855816444684058535829252371410910258278129511289459476774437763981009980408509740300150926377968826021013202846788045789100360428390958294444815669327081307452982152282250026574078440527443282903969997709066414866119280559961934287987039196354424439439847848509929160276079378931569999232689467902438717400480391657815513354076252355400050625892925643362738520614204063583258723022086029657064458576231492443852371513556121361520846597497684224085142324813699359429450160533319213501187045036989041050093398624575719854018544784186875921202305955909616481006702189178133551348755604199173568493954402967949225173507072188273818131375359575912030762671438111092690769017339896544268941890216824031188830444646683543918622647062209566458930028743824820176663952188780186146619063903565111300501459073822520851161630089730767743329592399145538784129541355463129003927976935581094224148047925252962386179510067623277851180830852950691780185581996954009535122497807235137634950695119106663694812006495122628957122324658261933055139793354776306125269339064472032955654110163790055138191039329941909947430965581070017289872450688607315489943620141451643071504246680971404601851630821170119296917998644681197709736074559576327415715739068004162063158489469809017045231195777488772493575744017839713960733375373284393109155147817299700222015873115026758263617968407116271605014530786448201870896776715186330071595463178073020893743638048526700067290952669053353351374732562540996236707135039108522853436859962626178823328751473927460460694498281774068287972101397059143600149968364493875234004646801113445970348673787480459641659306928769927764409280099129335040654960463465402424033001155429485038244169805370004993076213053125750058473931954713917530705981148475447816707232272662074284961449816163321973860792911789951670713808673822471787685942660862957614542263009467997481138819660856239780364567958362922046121195852781866176335696085606187578069607060458938865149008945206841215101843157886752370100315029593913604157319923003689843193243372533813355156604075613831436039250435516980727884064182410879819608365470340764977182659312027605555965917540103716536481485321675160852407266530014381018080507164594888968723070172698713857828879467541885191807340524317024979795871393107089680796743796474245178059487413001299962509080337064103702658932051257765053420425695242771866380197684381159128448705344529696096641487901968156956482212812566565753838235821480876697083103924530943759906613559634427104622376632279224148454048905174657816853266502124036600052522553255060735333872455669142987236678373850933180085018220486460915792201520316856264661415783441108982466418203932014261035016590946785268623512644799639799179274893222150343922685760210570193676453254150476064654538609318512899673756115791421142241059062043684446485373244848419167257004831169566394513350480353612537893486619126857675822335765823094786) (instOfNatNat (nat_lit 313087923761608803436765481972358871860248790415443850446915425703595707452226330720250984253080193620404687183576189348951865514133483174110234808745618138059376362792565011416873543529967652678169201586626665417303424973642998665076862848579221051053436612570356513400503712973666827138345190181692978232129171784800414336313879961285018809624342037448623491143593670510224759468395269398788504838124862165172245196713510559922015394255396266346378741112117470419089381158735931222085610622703383572091422106658979662902479551626187499901929511015764263791665756855816444684058535829252371410910258278129511289459476774437763981009980408509740300150926377968826021013202846788045789100360428390958294444815669327081307452982152282250026574078440527443282903969997709066414866119280559961934287987039196354424439439847848509929160276079378931569999232689467902438717400480391657815513354076252355400050625892925643362738520614204063583258723022086029657064458576231492443852371513556121361520846597497684224085142324813699359429450160533319213501187045036989041050093398624575719854018544784186875921202305955909616481006702189178133551348755604199173568493954402967949225173507072188273818131375359575912030762671438111092690769017339896544268941890216824031188830444646683543918622647062209566458930028743824820176663952188780186146619063903565111300501459073822520851161630089730767743329592399145538784129541355463129003927976935581094224148047925252962386179510067623277851180830852950691780185581996954009535122497807235137634950695119106663694812006495122628957122324658261933055139793354776306125269339064472032955654110163790055138191039329941909947430965581070017289872450688607315489943620141451643071504246680971404601851630821170119296917998644681197709736074559576327415715739068004162063158489469809017045231195777488772493575744017839713960733375373284393109155147817299700222015873115026758263617968407116271605014530786448201870896776715186330071595463178073020893743638048526700067290952669053353351374732562540996236707135039108522853436859962626178823328751473927460460694498281774068287972101397059143600149968364493875234004646801113445970348673787480459641659306928769927764409280099129335040654960463465402424033001155429485038244169805370004993076213053125750058473931954713917530705981148475447816707232272662074284961449816163321973860792911789951670713808673822471787685942660862957614542263009467997481138819660856239780364567958362922046121195852781866176335696085606187578069607060458938865149008945206841215101843157886752370100315029593913604157319923003689843193243372533813355156604075613831436039250435516980727884064182410879819608365470340764977182659312027605555965917540103716536481485321675160852407266530014381018080507164594888968723070172698713857828879467541885191807340524317024979795871393107089680796743796474245178059487413001299962509080337064103702658932051257765053420425695242771866380197684381159128448705344529696096641487901968156956482212812566565753838235821480876697083103924530943759906613559634427104622376632279224148454048905174657816853266502124036600052522553255060735333872455669142987236678373850933180085018220486460915792201520316856264661415783441108982466418203932014261035016590946785268623512644799639799179274893222150343922685760210570193676453254150476064654538609318512899673756115791421142241059062043684446485373244848419167257004831169566394513350480353612537893486619126857675822335765823094786)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece340_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece340_q852_oai
