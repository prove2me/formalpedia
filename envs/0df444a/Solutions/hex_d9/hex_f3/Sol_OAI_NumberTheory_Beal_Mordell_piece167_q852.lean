-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece167_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:30:04.348801+00:00
-- url     : https://prove2.me/submissions/1cc3332b-60cb-44d9-997b-87c4226f64c5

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
private theorem piece167_q852_oai : Chunk 3816893837 3817048780 :=
  certify 0x108ae475217231d437d1a6818b5d5bae911390d46fc901c84c69b8d0a7a0c808a07ff1f204d197fb0bd04090fc4e8aa184a7f7600e77b91cce95dc0f2ddf340f65e73097367bbdc7439dee4733a57703cb77cd0161223188a0a4197439dee4733a57703cb77cd000a4e24090db161918758adc2ef42cd34430195c38dfe90f59798758adc2ef42cd344303f0437584949698758adc2ef42cd344300cfaba9e1049390d706518eaeac8ef4031c856c65044724ffcf9923b595943f4a836c007d30cdb5cb88c6dde1cb5a3071f14fdd99713143c0beb16fea806eacc6adbd700edbc6428932ce9a94f8aaa5c4d50bea72402af3f80a794d51173c65163a3723b69e83379ac1e7a8806fa101bce899a531f51c037d080de744cd298fa8e01be8406f3a26694c7d47036e9e272770fae899f804fffbbdb604fc17cfc02a28f4a450a2dd1bbf71a35ae8102ec52fcf47b894ebe3f982d74b8b52f2d3ca092ae01cf229bd6517ed36e4d38cbaa2e5b05e7dada12aa06b3bef25d10a332dced103ebd6217eca9f80d5006ace5c75ccb23b440faf5885fb2a7e007d1b8836ccb2ebced103ebd6217eca9f819b126ffc849ac3b440faf5885fb2a7e066c49bff2126a8cdfd10a8d8a1d7a68a380e4fbf45a60ac01f1672e037c40a280e4fbf45a626fcd172a3d65e0393efd1688ded8888b8d74678b608a78003a79b44ff7cbb4727dfa2ce9155271652f069d83734b0022f8fcccbca596393efd16602b860132dad81672008eee3764824c02bd8a2a15c300996d6c0b39007b7d493eb78d10494180a0c05060283014180a0c05060283014180a0c05060283014180a0c05060282f14180a0b85060282b94180a0aa5060282814180a09cca08f2e31f95104dba5ba8819411e5c63f2a209b74b75100fcf7302cf70e762a3e9201f9ee6059ee1cec547d2403f3dcc0b3dc39d8a8fa4807e7b98167b873b151f4900fcf7302cf70e762a3e92008c4e7f199ed03c24b470046273f8ccf681e125a380ecf1c8336668dd4b54500331907e29c8cb9b80198c83f14e465cdc00cc641f8a7232e6e0066320fc5391973700331907e29c8cb9b80198c83f14e465cdc0188ce359ec7cf6a753dc12eb60066320fc53919736f462338d67b1f3da9d4f704bad80198c83f14e465cdbb3a40e858ef794c975038f3ac80198c83f14e465cdb73b6c6f2d74ca3817fcdd6a6043c9bb2c28b40d36d8edb1bcb5d328e05ff375a9809459b861f116934ccedb1bcb5d328e05ff375a98189f4218268a930ccedb1bcb5d328e05ff375a98189f4218268a930c4edb1bcb5d328e05ff375a98071dcb672a328c0b7ec026ee61c76df5e9201c772d9ca8ca302dfb009bb9871db7d7a48071dcb672a328c0b7ec026ee61c76df5e9201c772d9ca8ca2e2dfb009bb9871db7d7a48071dcb672a328b0b7ec026ee61c76df5e9201c772d9ca8ca282dfb009bb9871db7d7a481a49adbc43249c5bdc98699f4dd73d68a06926b6f10c925107a6e2a509e65ae2860122da5b31e90efaecb59ca252108fa38048b696cc7a4200a4e613932e9d27e0122da5b31e906d408f3476a780884b35bab2001c07f254a356734f3b245b4b663d0144c314edfb9a0cbc13c2f5700b4c7d4cc56e359b6c48b696cc79e0651c07e06910f8f0cda6802fd51f3e0a9730c899ff8e30e0328e03f034887c7866d34017ea8f9f054b98644cffc71870194701f81a443e3c3369a00bf547cf82a5cc2f2f8caf634c8328e03f034887c7866d34017ea8f9f054b985b8ee931464d0396354696a24f18ea9a01c7eb72a53bcb2ac77498a2e490d9ea3b368652a93490015b8d243d934f8ee9314542a4f55ee8bfc065e820133b9aaf1e89bde1898549eabdd17f80cbd0402677355e3d137bc3130e82875943a5f3427e0058368b732291bde1898845b5d3973a84deec3ae055b0008a71152c07f69b7642d270c479d6f78622080569ef2527a0569914d00a0c3668ae65169793045196f7861a1542634b517d832154500a0c3668ae6515979304517d61861854afe93ea7330eaf745f51009812fb35a2a9996047e6dc59a269a881c3b0828624cb2e0fa9ed30ad543aaa01aeabd2c3554b3523f36e2cd934d440f3b261c50ec2080b58a1dd3a2c45a6efa4805186733fff28a08fcdb8b2c168c38c120c40af2f62e9c9e7e7d164c5475b00911f90d36abd3a9d766da57459e3dc9e2488290a28148510241868000a7ffff801828017c800027ffff800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3816893837) (instOfNatNat (nat_lit 3816893837))) (@OfNat.ofNat Nat (nat_lit 3817048780) (instOfNatNat (nat_lit 3817048780))) (@OfNat.ofNat Nat (nat_lit 22010318420135240517151240264172958625853064855929141551739876121741174006233491566162225653124657613325002144048944563063757750643011494347014031612949127830587739096343558916749165988274999077718093261239712226925564314657437885655471237349938416897358333364811170527517475111352589294074643403236148660599276670190943939690956340637279145701009125097108726883005594000006295705208555494264159429055586147273935716509818353003283390052729352559828284204855582409753657211419474494353806665959346168817514566926943085949692689557225836765637137400852750988077975084596362146511827560899847378047501631072891016300940370780247775309953306460459746095920384027054850790728774553674996870429899073506850666598076144016495019147642792648144425293939997383500788699494784036610317869596693354700831621065327906253325665285988090532137365412399171081892021682436969467032483338659121857405212510518991286841224230324195142381757760319109059512963371199439000051511606220679236388354242314275154334659283149773664646072346340136734996621855626584462508935993486633781880245784337267842782011834269648985503237948678918057657477216660126403584667494466854747535462049956946046059230003146039288393282565668698630530912385853116823568304113377240788078667163400414160809560946575471290783420856588191008794914391422181380252130972562258450420056133913580069365468651542132005471979067214422744157595223659971546943816808088690015914457958069836069070680001926658975743739374660525612135244703159005403923937422104435460925482146491744570339143813040404093531079196206027185002029116632818802977510274122914278404595152077379676181518192738900389658316974505642463464007577146528102480549436646354759327666686834282613813154666233282619362121928209719864736244262502907356517837152438012549314936467861081908640185121309897502679666832421203725516060005375811746151712984478093267624761788844338601299537854755108422415291238077869765351835629371979171259239976503474102798067531824938279642322500839645102195058562903428671971893599018940491555151493484183783217552475874330085495866786495487207983069290667901738748195256658906499894876412846085207650190179298855985758537944730334803535082861759393057405832909332497843081707989512373473711379023142958098438403727962773418614195716648692343107646058543580452788294468713482856543737101550438824943935800758255867542146010748137969054707573029543596189178528781776611717905327536105732604303089852565015967380258056592910324247077367023620204019015783089543288592621558696245081781445558381059007293564722408674132001812913058153732354370256550494588310260868179200875730342809680834802717338811566123704066426175067513943876824052591382010087321673302085160986506682801707945305392661291543902567909478675743035336748687164154427354336285026526636335160282498869364925601864452251589036441595122225469797983015627023731820483765118115636603456019836279270923153567079201368671665897245791328575172370430494044342998447010826853560187184021718905966034462869162524983276586855103915920320831782760527846891393049750811168227945414563533345309636538158906400434962576730070785442281066215987739908014358773872069854701182752212187303512218102204102972597604165324768261008283088223770168258066911761635300485777084136340672827401020704188822318646245402585239561535030427463734063915902265667974335012308168295857501642476061517754725443242354084513031718680823974767444368306674455275130255154282054613783104206226385137110708344001207608441023420859085576462652051056299204825040118774166643858963901206158262017131927109173505420914717160326053155565744486530317557757021133224798114843600259056870832068603171295530329670300443008942508751122338013266657097326717319966197672742220798783159191234019224558790647114171622570780476126550056723503964957572845753026921501183486257491080655652917965457590062308678363438800128207320469804539711488262144) (instOfNatNat (nat_lit 22010318420135240517151240264172958625853064855929141551739876121741174006233491566162225653124657613325002144048944563063757750643011494347014031612949127830587739096343558916749165988274999077718093261239712226925564314657437885655471237349938416897358333364811170527517475111352589294074643403236148660599276670190943939690956340637279145701009125097108726883005594000006295705208555494264159429055586147273935716509818353003283390052729352559828284204855582409753657211419474494353806665959346168817514566926943085949692689557225836765637137400852750988077975084596362146511827560899847378047501631072891016300940370780247775309953306460459746095920384027054850790728774553674996870429899073506850666598076144016495019147642792648144425293939997383500788699494784036610317869596693354700831621065327906253325665285988090532137365412399171081892021682436969467032483338659121857405212510518991286841224230324195142381757760319109059512963371199439000051511606220679236388354242314275154334659283149773664646072346340136734996621855626584462508935993486633781880245784337267842782011834269648985503237948678918057657477216660126403584667494466854747535462049956946046059230003146039288393282565668698630530912385853116823568304113377240788078667163400414160809560946575471290783420856588191008794914391422181380252130972562258450420056133913580069365468651542132005471979067214422744157595223659971546943816808088690015914457958069836069070680001926658975743739374660525612135244703159005403923937422104435460925482146491744570339143813040404093531079196206027185002029116632818802977510274122914278404595152077379676181518192738900389658316974505642463464007577146528102480549436646354759327666686834282613813154666233282619362121928209719864736244262502907356517837152438012549314936467861081908640185121309897502679666832421203725516060005375811746151712984478093267624761788844338601299537854755108422415291238077869765351835629371979171259239976503474102798067531824938279642322500839645102195058562903428671971893599018940491555151493484183783217552475874330085495866786495487207983069290667901738748195256658906499894876412846085207650190179298855985758537944730334803535082861759393057405832909332497843081707989512373473711379023142958098438403727962773418614195716648692343107646058543580452788294468713482856543737101550438824943935800758255867542146010748137969054707573029543596189178528781776611717905327536105732604303089852565015967380258056592910324247077367023620204019015783089543288592621558696245081781445558381059007293564722408674132001812913058153732354370256550494588310260868179200875730342809680834802717338811566123704066426175067513943876824052591382010087321673302085160986506682801707945305392661291543902567909478675743035336748687164154427354336285026526636335160282498869364925601864452251589036441595122225469797983015627023731820483765118115636603456019836279270923153567079201368671665897245791328575172370430494044342998447010826853560187184021718905966034462869162524983276586855103915920320831782760527846891393049750811168227945414563533345309636538158906400434962576730070785442281066215987739908014358773872069854701182752212187303512218102204102972597604165324768261008283088223770168258066911761635300485777084136340672827401020704188822318646245402585239561535030427463734063915902265667974335012308168295857501642476061517754725443242354084513031718680823974767444368306674455275130255154282054613783104206226385137110708344001207608441023420859085576462652051056299204825040118774166643858963901206158262017131927109173505420914717160326053155565744486530317557757021133224798114843600259056870832068603171295530329670300443008942508751122338013266657097326717319966197672742220798783159191234019224558790647114171622570780476126550056723503964957572845753026921501183486257491080655652917965457590062308678363438800128207320469804539711488262144)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece167_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece167_q852_oai
