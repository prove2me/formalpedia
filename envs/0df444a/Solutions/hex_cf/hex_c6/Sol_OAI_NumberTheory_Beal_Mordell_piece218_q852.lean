-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece218_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:28.546145+00:00
-- url     : https://prove2.me/submissions/e8774dac-f142-47f8-98dc-45fdf37ce239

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
private theorem piece218_q852_oai : Chunk 7554130284 7554787076 :=
  certify 0x36d61d63ddbd8b6aac10286cb5072af3964d0ee65816d0b5e1ebe13935cd5c9028a349284814c26e755bb212bb27b6ea469b7b35701224902d61f7c35fcc3de2b58ed1dd2c8141f59969602c4eb8fea7d87978746e14357d9203ee6bececadf70cb3f026dd89a98260cd21faa0a780c735253940b3ddacb0c0a657a83de60c91fbf8605a0d6c49e202e5a6d040fb213b28540d091ff860400503ffffe349d59cba0cc8833040dc1ca0bd6acd1673ef396016117e39397b714af114086553d511363a4b847ea6808ecb40b33e9cc28f65c9021fe3518d1c8bda77b399a00e86ad04dd4df666ad140c61b2cdfe5d3be750199601d701074f861000ccb32402a9522d691f1a3f9148e05afb95a3f7738abde4302e38942d7fcbcb1b588a0488210d817aed78dabf4b009166c05673e018ac8206824ee62c61f18691a3240953a6cb1f60a81eb1039606f1f14e607a1cb2f1a12409ea52873a6505e754b296012ee15491633da65cb140621fb115fef10efeba8e0113cf29cd82669ca9447036ac616c4e1949b37b8a04373eca09e6c32cd115240c9fb16eb9e8b6c99e81a7b6879c90fe7c455f1c079d091a67ce6d753e28e06689ed98bd4191c96d140e75fad53b857efbf5228022c9baf10f5135374102eebe8857be5dc99e8e380f0cb7a4ae4fb8da7445032afd9b76e438180318a0066911fc9b84373d3040ff4785d65fbc2b40e86034f6c17af0756e9e04301dc74273fce3d48e8a181b2b1099b5fa9d9be4102877deb53c85f1b5ea8a05edb5a08ca7bb29a3f0027583ad9906289b815dce221a7f49fadc0ac299c5f714ea821e80cadec221951337e94102b59f4b67d0a5444082051201b7fe1c9927cf40b389c7c3d0b809037e058044376e593eec5bf02e6b1a12bbb286c2a6e258077bb66a9996b60dc06ebddc8ea1c0d8d76037fbc8fa2b4b1330288d4291b7df4e31d80c21cf1cbf944831fc51c0d8611e7abbf6426dfe7ac6968efcbb1d054301a30688205872f70e996efeb2069f5b01d46b3da36fdd1934234385345e6a4a58183871c60d1cac6ee30c062f7d6e436f4cd9970f9606b2b63fb4503b4d3dacb7627af766322739a9602e6fbdb0077c97aa521cb5302528f83f58a1ee69dd80bb1ab61abccf4bdecb030ed787e1acbf4dadc4788ebccf34cd6cefd0d76b62cc9ada86e36a504c6a48287447aa050e4507a7af164d3ad6d2a3522c8d6ae741a4816071bcc6fc5b68845ba3835984054687acebf26976d8154b8e4926639e542553f375102d5dde2762eca79b775a0caa5537bee9320d013c0a452feb77fbf18d8f2beaf82ed2774793ca3a826d9e41c2a5bf89b57443cfdf9fc2682a816081ecd8cac65038faed1b15e4fffca40388a05c084ebc6217b58d42c0e52db7cef9abcfc33c14a38e3215b59e4237b35a163786d77cf640a221b30e56f835975f55484bab9de00b2db6c702e4d25fd8df7ad15d81bd5f73ee0efa98dc0920fe31103196818dd448a6b34d49c3d018c7099ed7233c31a7e9205365c7fb78d3acd40800ec800757ffed7ffea800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7554130284) (instOfNatNat (nat_lit 7554130284))) (@OfNat.ofNat Nat (nat_lit 7554787076) (instOfNatNat (nat_lit 7554787076))) (@OfNat.ofNat Nat (nat_lit 345931488169293920114454526710515385244674560079074165125047118536533563492930449557045987178242349222349602896036833973715917548010344574246023141511343528708964163277244154788278201405524336619164121628433446697720847492728350998017069175937179779545156187197726558465693525839858046052640718606816884261716705028203705668213518948881743188264720226416049315648669429448623139822464082405583316402817544339983140765675742262241914948127267722378169241694283213073772362506342562511536256965296487705876346742582629350976289766247072028704229207456484455675333394146418996510053694483029491667086282451744369284250649950896629099510185551417796259948380109659937460594899357346991437683275264850067961564073796641625699983545400448184131804977059931712361388741845375143187653658084116414555121647528965008328988490083145189357307826765461483480203598952174760765170023288266040620251686201815039312943526248608177075463927611791924270045070670301891087515475544358615633565393427334750975271985695450584911498893228484713307497917003257243573350876701060587747591113142328995096929466520835089386849903917492439270827036130490036367659734963033313184260580696983638589692520819864715374143911765338736586411886447408660028168359521096257725587921448849335339353747248294250892022266088927742558418183138006232051666282930235424928975666512817681080999451530604379953768584700252270667269938671163289801347439949538380043534684819885296087337329740918406083930217514400696762674520319840760345704441577041974305029181732258635162341726052055324798340805345017181791538139378925895264558065884843452003831252923037584584256077663422063627851109574316994483670413118865231515446024572420432751466057864615953186618215008162182814670182040579925734375463865368484461997010451601878117532369356970426570954497060471223738876128522433517459727848140122007034591987887366997647772436029754655185131015779035371975451388209951699238431580395857670795271767038168059312007235021192161309838819620899707604562803547883086562166304988002395855646657636173083802388575681561129569509825567682079222662778409527344585803001998463368613512932491730264261386309262807360334858422944697911087548712069861703574912021937236770669305119345827387516296921901813683051605727326904741413583860025698355352121998940469459084764233951367490865615085204335909695788008315890827696165122451762743577820730244968554759854673214827595275336586320390403219872962080287839655694217312969338921926233239787139572466856543812694763823221658282721483763463033372959250045607564792304628057854412168297327322048146042500788274438469209551324316988969717699967552433995265682945025906954704737024661594266221163382950068225) (instOfNatNat (nat_lit 345931488169293920114454526710515385244674560079074165125047118536533563492930449557045987178242349222349602896036833973715917548010344574246023141511343528708964163277244154788278201405524336619164121628433446697720847492728350998017069175937179779545156187197726558465693525839858046052640718606816884261716705028203705668213518948881743188264720226416049315648669429448623139822464082405583316402817544339983140765675742262241914948127267722378169241694283213073772362506342562511536256965296487705876346742582629350976289766247072028704229207456484455675333394146418996510053694483029491667086282451744369284250649950896629099510185551417796259948380109659937460594899357346991437683275264850067961564073796641625699983545400448184131804977059931712361388741845375143187653658084116414555121647528965008328988490083145189357307826765461483480203598952174760765170023288266040620251686201815039312943526248608177075463927611791924270045070670301891087515475544358615633565393427334750975271985695450584911498893228484713307497917003257243573350876701060587747591113142328995096929466520835089386849903917492439270827036130490036367659734963033313184260580696983638589692520819864715374143911765338736586411886447408660028168359521096257725587921448849335339353747248294250892022266088927742558418183138006232051666282930235424928975666512817681080999451530604379953768584700252270667269938671163289801347439949538380043534684819885296087337329740918406083930217514400696762674520319840760345704441577041974305029181732258635162341726052055324798340805345017181791538139378925895264558065884843452003831252923037584584256077663422063627851109574316994483670413118865231515446024572420432751466057864615953186618215008162182814670182040579925734375463865368484461997010451601878117532369356970426570954497060471223738876128522433517459727848140122007034591987887366997647772436029754655185131015779035371975451388209951699238431580395857670795271767038168059312007235021192161309838819620899707604562803547883086562166304988002395855646657636173083802388575681561129569509825567682079222662778409527344585803001998463368613512932491730264261386309262807360334858422944697911087548712069861703574912021937236770669305119345827387516296921901813683051605727326904741413583860025698355352121998940469459084764233951367490865615085204335909695788008315890827696165122451762743577820730244968554759854673214827595275336586320390403219872962080287839655694217312969338921926233239787139572466856543812694763823221658282721483763463033372959250045607564792304628057854412168297327322048146042500788274438469209551324316988969717699967552433995265682945025906954704737024661594266221163382950068225)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece218_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece218_q852_oai
