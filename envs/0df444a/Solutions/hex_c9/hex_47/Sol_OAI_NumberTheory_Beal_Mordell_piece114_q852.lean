-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece114_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:57:09.748992+00:00
-- url     : https://prove2.me/submissions/741ae934-dce7-4bbe-82bf-38cfcf00da44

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
private theorem piece114_q852_oai : Chunk 3802668984 3803261172 :=
  certify 0xccac3c6d8fc4e7092ba74f02569b7d46cb08b954a8a068648e727332600af0409d669dfad0dbae601e675d2ee9938953ddc7a6530b474567b5bd37a3dcbc77eb474636aeb81585a4d6c2ec874b8f6b624f20bb5548c201e381536f105dc86c398ec0adc5c5a49eb50de1de8e05535a9f15eb59dc25e724094e1e29d6673d1bce86040a061cee4f98725d0409c9404fbf846ca8fe58e056058faccfb3255f57d240ea4812ded8f4e199a081045917640a48a548b0c901f91391239810313e23a58127bc1dbacedd7ebf8052c0c9776512f060b93376648137a4c90deeff8c1c26ecd02ce65d6553ac8d84adca581004cd003a05146856a69096840d2c902b7b61ec0be71962b436580e94c7847e9517fd09ac9023d28fc78a174f74a363811c448cab777d9cdf5c5022fdb3492c8dce51888a0463a07747a5688b5a4f240ef07ead02d8f5e050f7afcfe16676d17071cf0298ae639af217405bf8a0376e3a34977e8bb53f233f540bcdc5bb17e9609a7736798f8f30b1202ad9c1d102a7a7060be472af5ee181309210e1f61b1b35ed30d35951c593e1bd3fed76c1844d58e7047de705d4a11e1454b4c0a34a006f8edebb275dd0b7a5085fc053a96a413408792ad7335c392d5e816ce1d6adc809b30f41027b5abcd473956f85863813a39803f30e5cb57131c08f6a0f337acdefc1c98e03acd6912ef5cbd21a147025b7bd937a5beb78f1699a0499ca61a9ec09422e0c703c57323b9e8932ed97638132b9a9a68f59cfac0a293c0802de801ea9e55e0e23b6832c246da6813835efd89eb1cc68d672c08de45747fda92a8060929e049e6474f3cc9ab7d4c644f025670e0fd8d5313b39d29a04cfd758523145f5d1bb2408dbdb9229753a3b4993a68133023b8c17a0034bea64d02b99ef8ea6e0017087a38097c4eb4c5cb4b491771c090bf9e46531b338dcc2a6811ad85cbc3f89f2036d490248251ceb5c0949e99d29a04bd6b27505785e6948fcb02618be509e73c28edea3815d3d6af6b532d2e3e51c086f30b42ce8ff7e120812d54fe2cbd26c040351c033a23ae4cf29a7d0686051ae5cdf1f4144b8404702684cc640d473d8e468a047415bb684a3b2d7e3c70277e4409f2b07e267a03f0030c872886b1c84302ab8b450de194833328a0453e5c5be594b14cd04082c18f276bc2cb3c3ad9604d93e512cb24f2e897f4b0276dc6d840fab7be0f369a0597719e3c81d8fe6f40802ef802937ffd47ffd0800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3802668984) (instOfNatNat (nat_lit 3802668984))) (@OfNat.ofNat Nat (nat_lit 3803261172) (instOfNatNat (nat_lit 3803261172))) (@OfNat.ofNat Nat (nat_lit 333356496148298362657378166618285549375635444793333271163328350888757774475812762864972170175905244726907727673845805726504162355184840340148204484076123389415245055746861140491532317302670159452579409199942564010749007625027105401782215877412884861031034215639237380938249200026120710434287102800607697651741953953718565604072832533491207909926037805581538892578443086830229257040824559288634195215685778522327713481435522982806082698948085378973379998931145146964820265748399255798485009319846832083122345439411491224370708125016936340498025825512051386072525113762510889230712714797089488674667564946253892765076999758712549119358998010817279910439821117564615762445232672660900116557337512445982832170288571764435999666932319806824764249499078541944141523025938792497324273831911979668209945427166454980923988791868651419067751424536628901188843233475411720572948936859173431389205282539482857018092723465559051925038368672855724626131836205548094018535064984260848293993946426818537853047980613588577714277822240705855568006028311646011125569169678694332318415152421486393623410005498738711693738360317539518370836726597403670180585786755414969981554719492048266036647439841105559816405459158307011747639315124800989046967428169734478754467520784960803847518448200457951798377824365582308975359147971491745969423005022665648429071665966820724960552725547004307200528098907895377286416641835558787426645766257280095957711871335466142653130482506962441339923408093593657079107813274352045805233483088017995962938698898855025957510490527556035506686090049780980742918350364514776707523154200904606596769877787683677060973741786050025510485707919824702363271316281947295413160549974081378006751474526464035310526714090574079070407808146017651931172149950356203867473752912449656230279492010578747414273940181977126129548073652378613069100660726090713560222900428893808823951507809539227230341889673296945263770314457820813634193971263360512062123906709057163036466413819498562351843627141547632503316346766127591217994036805342294239297059266694953581417469373637103989043525611882237400525266788885449348557048981281047154301179231422187673254047223130404556892536832) (instOfNatNat (nat_lit 333356496148298362657378166618285549375635444793333271163328350888757774475812762864972170175905244726907727673845805726504162355184840340148204484076123389415245055746861140491532317302670159452579409199942564010749007625027105401782215877412884861031034215639237380938249200026120710434287102800607697651741953953718565604072832533491207909926037805581538892578443086830229257040824559288634195215685778522327713481435522982806082698948085378973379998931145146964820265748399255798485009319846832083122345439411491224370708125016936340498025825512051386072525113762510889230712714797089488674667564946253892765076999758712549119358998010817279910439821117564615762445232672660900116557337512445982832170288571764435999666932319806824764249499078541944141523025938792497324273831911979668209945427166454980923988791868651419067751424536628901188843233475411720572948936859173431389205282539482857018092723465559051925038368672855724626131836205548094018535064984260848293993946426818537853047980613588577714277822240705855568006028311646011125569169678694332318415152421486393623410005498738711693738360317539518370836726597403670180585786755414969981554719492048266036647439841105559816405459158307011747639315124800989046967428169734478754467520784960803847518448200457951798377824365582308975359147971491745969423005022665648429071665966820724960552725547004307200528098907895377286416641835558787426645766257280095957711871335466142653130482506962441339923408093593657079107813274352045805233483088017995962938698898855025957510490527556035506686090049780980742918350364514776707523154200904606596769877787683677060973741786050025510485707919824702363271316281947295413160549974081378006751474526464035310526714090574079070407808146017651931172149950356203867473752912449656230279492010578747414273940181977126129548073652378613069100660726090713560222900428893808823951507809539227230341889673296945263770314457820813634193971263360512062123906709057163036466413819498562351843627141547632503316346766127591217994036805342294239297059266694953581417469373637103989043525611882237400525266788885449348557048981281047154301179231422187673254047223130404556892536832)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece114_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece114_q852_oai
