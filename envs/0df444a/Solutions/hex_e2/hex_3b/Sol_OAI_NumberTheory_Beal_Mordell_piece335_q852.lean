-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece335_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:36:52.439481+00:00
-- url     : https://prove2.me/submissions/8121034d-c637-486b-a58c-61e972a189dd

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
private theorem piece335_q852_oai : Chunk 11458395405 11460287332 :=
  certify 0xd1cb24df0136e1c85b0cb02ffddca072f480c7e13e580560034c0c03db68b04503b66b84e6e39235d89992069727ec7bcb06d9223f240cb0e78c3030df340678e06a3fb800a6204fb9d4303cd025d24c1371972060f362ade10dd1fc8c301821c57b61d563201f804449e2a81a19e478c1009801082698c28d2b5609a032eac99a468e29c0bf011f3a175f31662f1d81b355934b74fb7915cfc9034b264192373f0eb7a01219402eb64ec9a4bc30284c5927f11334b1d807608986c29ff89929a85b4c08186b8ad78a5fd6ddfac3fb282f269d13a56cb016d7237f8b50b359500dfa205a8150ad76b21db6eb6a4b5ce0cd321dd7c8a005dd36020928d882f40418b7097df781b4a2482ba6074d6e773e13d9b2e26c04fe5fe8911c27a0614648d0c269d38c3f03d7d575c8cfeeba52b6d93abc5953d8a2e0d81c4bc9616b4f6a00f68cd1799f76426880b7eded15024efe6b11617fb91b786e3de7da4b6d8c550ac159235afa55037bdda1f9363181feda980b7eded15024e0264c547540b7287e618014b8e200e20b0daec0920bd69891af794f3e281cf9ad30cdab2faeec0f05c0a0f19fecd83aa8661b57ab09210e22c902d79d058601b8b710a6f5cfea78056921fa9826db0d9b13e909f68633727e6381869ee60474fbff2c203299411b021f946430d8ebf5762363d2599db5ca0ff3c17d30081de5259617461dc003bbfffc4325806b03b34f12edcf3408c62fffa3709b7d41839607b2522003798e4e7cb140c2ccc0ffd7d314d97f796042e17f563ac6de2b1c301e24cacd7d9f9742d6aa5803586ffb017eaafce4c5000606603840f19bf22e3818e59062510316beec0a31e3b97d85f8db8a081c187ca937b0995b51c502866f7121783777e7b23814f06d10a196bf7695f1c011b57c3de206e779262816fe802c0db95f92bf0c03bae480d23a462487860531e5ba3f6fd1048ac3002ab513a19713fbb7a0297355e5f82d9974b040c9efc55ba977587de8189db88a70b2aa3c6fc067d62984fda6276c898e0580f6f79c5d1bddef40e930c7151fae66bf402480592008d7269ab6dc0ad17a3961ce392addf8e0583d3646cc2db564ecc703743b25077ac0dd2b6180b373b8e6c0f282dad89f5b5c02e173db4c5c8496def5db3db41a55dcc41f5cb00fcf81d3fde329165f81c73050f630d0c2dbc671fc69d2c81d8f7656481a6bc7a74ea71550efc0568aafda873afcaa3e22680ee778af0274b4cb80e73aca0e20486875628111fc704e59ceefcbd01434707b87b215f8155658152fe9f38f55abbdf2d64cf92f3cf7606e549e03f41e7b1a3a603603040e80b2749c4a721d760251482eb8c64f1bcb5abcf02305cbf775abb61af03038181c0c0e0703d5f8ee5a48f4ad6037a148312eeb347521b7fb920702e628365ccd322a045d81141b2e669915022ec0ce0b0995afe88ae494cb0a7c74688482b33b11a894d293dc047976de9ffaef00f9e003231942e3e44c37d570bf9e56f7a8003b8e07357ef827640af0331f0eb45cf74878b2f3365b36b99ca34ca4078b7e7bba14d8b689973877c1f159207357ef827640aef294dcde012821e1f8b56581930fb597135ad578fc0c060603030181897bd8f04d7eb29e8412c0ba54501998f1a4bca3faaea295b5922b6b07270d87184ad4437f47f8ef3957462820ab2001968b80a781db2f7bcdb36d093a824dbeee58055ce035f1674b100e4132abe28ca6cf2df920114e29e5a38f7c12bf033c3652c435c980d99bf6e901fa92fca3e51c61347c46a3861ccd3d47cdddf2bd336a818116f7aa99e82cbd8007c7fff7bd1f5f2d2f5e786ad2b96041c3f09e4b097c5381d4b030bbd582da480ea17386581b62210b0f9665ad9ab1c0cc3e9a65f104a96b608e000c70222e22bec8c14301735467a3dacd0af082062850c73177cb5521f1408007c800457fffa7fff680002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11458395405) (instOfNatNat (nat_lit 11458395405))) (@OfNat.ofNat Nat (nat_lit 11460287332) (instOfNatNat (nat_lit 11460287332))) (@OfNat.ofNat Nat (nat_lit 20285388133692394276179362886182768878005893768628209759212295688161025472735765533523293468895909860349594190082248572701832976782131633471821192497152451287434638888150483049310746980464742078733350622584769778109938988220621911782013017203735028099865589314713311430051998288636063896752945572407145298223092123539346782194749407211390861618614100098491063844611252075877550338996972543576413822422696783024104230013834908739508230102956127776568125428652896515274203078111216031140505719159172964674227733450174049194406281810906485267288039318078630934728066602396571938104877320587454208741682045656607594890557527050979831508952299374724651502408777791722733624573508674846912979741781707172087982624838486992399564634133382001383575441305373112508872668581499098875232479859065495213755250376872328335806301550154357998307851947069755048484509777124785035402144860576606095761089634940927625175257279544446439282428687146630443934095649399522406120462524390297086865756597667621772480819727890636545651644472120668181022555558292444238311180954718266568607444060723114818844422750104127374924350112957201825445937125455614340419875216656256698758347144310578413951899363616220119565415665654950360855579371187696723117933179578882741729917311330412854860528050072408223812685115792685460864931694286273734659763595356750487284123241478995909304357858877365133191159776366560876129989027989746428227875251136383099611547430865897470295723083849575885228478398532866745840596995551478115683075994065821147459806266723820855052157649152776093733896054276273334367648669922609938937252940859464111151954921379088139960547466519749772624376794602885146263501506348927065833242420731069711622293666277974847786296425263312313864998657194296445647311629189047989494621912117846848219606108651124526555542846819824340616782599878639168040103449743397886190408824758518223194538377687915282027489604329383928161534663153539206669662430190707547181744535660581002503395309080876152253174363454436932374114974634067931974348208185481456040905770207498831217113459027763328799837515400363501831718225716338677335560236861502264705374086286681383454983568017027923988789582175016717121662963973716875301477502047462468243653587466280515616206551967018570911919352422308177227678117048977466855815258573126720616214080462118497643090037787653785342993727489745951072201852072347813827893549355144753036539308044929302152883169928517458123878354328134250657430483745051160931488535581809936449894220809703795459065243076545855281878085603273384885040331731565891576087829069176507685792215756119167451068285675915254522841441919767130514576745091713992579811900004446492013425593673294416239890159085288533557362589467949179555493641170313017756620359787350380844610555161931745198411154164063980656357470442407322195751526519941950723049053218315658240774559602924277634220697812696461228115614295207655198357371363138732050703128917076671469559596272111663528480789530398287793579207164044746356445901573639085323169430532516562782610231637289462471875990793739807429413100030023234260216714677222148034182433408648690864495585689073207242718567347067079062255204343310672757121522908562613362431914032737770266162683979171815049621670524338407282132472405703179892155661352062797102626464676265308969819784471946932948101536223860140974671349334767807397590062993783684783828922974696498528258) (instOfNatNat (nat_lit 20285388133692394276179362886182768878005893768628209759212295688161025472735765533523293468895909860349594190082248572701832976782131633471821192497152451287434638888150483049310746980464742078733350622584769778109938988220621911782013017203735028099865589314713311430051998288636063896752945572407145298223092123539346782194749407211390861618614100098491063844611252075877550338996972543576413822422696783024104230013834908739508230102956127776568125428652896515274203078111216031140505719159172964674227733450174049194406281810906485267288039318078630934728066602396571938104877320587454208741682045656607594890557527050979831508952299374724651502408777791722733624573508674846912979741781707172087982624838486992399564634133382001383575441305373112508872668581499098875232479859065495213755250376872328335806301550154357998307851947069755048484509777124785035402144860576606095761089634940927625175257279544446439282428687146630443934095649399522406120462524390297086865756597667621772480819727890636545651644472120668181022555558292444238311180954718266568607444060723114818844422750104127374924350112957201825445937125455614340419875216656256698758347144310578413951899363616220119565415665654950360855579371187696723117933179578882741729917311330412854860528050072408223812685115792685460864931694286273734659763595356750487284123241478995909304357858877365133191159776366560876129989027989746428227875251136383099611547430865897470295723083849575885228478398532866745840596995551478115683075994065821147459806266723820855052157649152776093733896054276273334367648669922609938937252940859464111151954921379088139960547466519749772624376794602885146263501506348927065833242420731069711622293666277974847786296425263312313864998657194296445647311629189047989494621912117846848219606108651124526555542846819824340616782599878639168040103449743397886190408824758518223194538377687915282027489604329383928161534663153539206669662430190707547181744535660581002503395309080876152253174363454436932374114974634067931974348208185481456040905770207498831217113459027763328799837515400363501831718225716338677335560236861502264705374086286681383454983568017027923988789582175016717121662963973716875301477502047462468243653587466280515616206551967018570911919352422308177227678117048977466855815258573126720616214080462118497643090037787653785342993727489745951072201852072347813827893549355144753036539308044929302152883169928517458123878354328134250657430483745051160931488535581809936449894220809703795459065243076545855281878085603273384885040331731565891576087829069176507685792215756119167451068285675915254522841441919767130514576745091713992579811900004446492013425593673294416239890159085288533557362589467949179555493641170313017756620359787350380844610555161931745198411154164063980656357470442407322195751526519941950723049053218315658240774559602924277634220697812696461228115614295207655198357371363138732050703128917076671469559596272111663528480789530398287793579207164044746356445901573639085323169430532516562782610231637289462471875990793739807429413100030023234260216714677222148034182433408648690864495585689073207242718567347067079062255204343310672757121522908562613362431914032737770266162683979171815049621670524338407282132472405703179892155661352062797102626464676265308969819784471946932948101536223860140974671349334767807397590062993783684783828922974696498528258)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece335_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece335_q852_oai
