-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece337_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:36:55.222484+00:00
-- url     : https://prove2.me/submissions/319a8315-a8d5-42a3-8151-47f8ed7f09bb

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
private theorem piece337_q852_oai : Chunk 11462023400 11463800520 :=
  certify 0x31b57cbf6c2b4eaa4d0c078781c3ff8d391a7603d08354ea91f8830459cb018be79ec730e34a6a8203d99780cc74a32d5fc7240e45b6494cc0992c76069ac5ee7ab548bcbb03a0ee7c0aa4cb9dd3a8a059dad56b28e2c5b3b012473098969ebe9ed7ee58055bd629fc47e178b166474c04eb943fd29cb99a76fc297e9eb1bd07c6c51c06a45f7ca851b4c176026ad9b6cb4923ffe40db8d3034a1138d8aa8761c64dfdd3e9d7b0ec836a1340d21cc25dd7956fa16860216baff0d823561dd0d8d3edb007664b2f031503c71fa04e979bc758a4da3fd7cf025218abfb564d76b93cfafdde02e92cbd00d79a053cabe4252c743baaa01935b158d31b0eb6e600125ffff1cfc8a5baeeda84cf74b9a076b6fe4c5ab6f635f4acb03d2b9d5715f32d6a0d8a04177f83ffd9cd16f42c702a1f8ca7449dff6244b65808b00768f67ed0390dc50349d76fd27f02401da692039ba677b4f426aa6a132407e8f1bf2d3ecd02de08104f4601cb86379e836c903d21a039fa1af934d82021c412cc0db9b40611c701fde74a5d11a701367d920730a73ef7b466d3dbc302c37d799da5257346e18194152c9d8054a554bc500d3a73cc34df1b79e6180a4de638ce8e9617310c0caa4185f9fd7335c8028a4d60b634021d0fc0c48efaf73cc047c5e80180352cb54b961cec0ad09469c07ce09ecf3f96064266708f81f1617bf00b719c6d59558209b3fe581cb4b0e0a0f595586fc026d444ac5d8d3468ed8e073ab3a552f96158b6bb2407b26e30671ef7337600f739db8025e3bae40217d4a35642283d9b860246b157ede76cd75882ced30113f4ac3803f54f71fbf17154f9cbb42dce4c702272151799c128d72064d88482e96486cb30403569f776aefc839053fe9a6011dbe9e5964cba6e3e1d0153676713c89934f9605314d1f67f46dea9f040b50483425b0a9619ab926816d3c3d4f3791c752fc0c98663fcd9c18ec9478e01229f9ccffc72f2e40567e7778b8c093b48eece88025648c384a6ab83754163e661997d78b8e0231b9d67a0a58dd1ffa0f6d703113bd368087661d92ccdc55bea698b60b14048b3891b6fa8069e89719e017d6d1629c8b6c389aafc4442c929a9a6f6481037e39ad6797533afc053d6b5f6c3f847bde1e7e0ae0357c56fe2c92882e3e369edf47e7b846c455ae680c3fb591c2146bb5cc20ee448918adf63524812b211fb5193ff30afc03c0cb98a12b193e8a0865a60692dac8371174fb6e8cae3d5e85e18843a346581f08167dec06ab26a673db82f816234fca9600ae6a581e4b9a669a4300f6f74b785c2edfde294f96b8063aa2050ec27234ed47515f9d660a9ccaba32781d14fa0934ec6bb2a995a269cf7d97825d8e06836afd342797457ffaba3cd776f1862bdf84269fcc9f32cda63de84d6be7ccb6519326ed9039d48341283f482dd7fe8fa24108ad44127505794ec2bf1738310f86a2c705d526eb4dad1f20e28cc59ef4403615ba57d8fc165be0315cb51748dbfc30677bc95786f06562be8a90d7dc4cfcc78a70c0173704959525080c0406020301018180c0f23d68641364c87f5f8e64049ad7824c63c97093c89ba20202e4aa5fb186ccd7169eb2e27813739478034f377963b1c0d0fd811102a516267e071f6d68c3c8d2c9887e38ed67f28de3815d0a62b67503058633422a155c3a8d1003c5100c5f42a6495ed4d71de4d6bb42187a142368ab3055db63a2704b9f4013bf41bf3deee4eb3ed8c117b3401d23dd1089595da6c896b4064e5ae5350170d3d0461a67fa1cc2911524bf45345cac70c04540bd8d874d5fc5c811cfcb75e936707cf003bb89e07521ee5c82e3806d7d143229fbcab9031c5e43721b7bae6000df692f0b64ca1db8cccf4a9b706c427688c54bf2a44de31966a80fca14e7e10c7cadbbc7f533fdb0be97fb7479e827c4f92bb68df3709e4ee836a9be0116c6ed3992396072b92db1629eaed311e71a7dd77211ea12e50a70c587e4a5a84fe6235aa32f67b684d3a1fae681894140d31a4c2001f5fffef50d9eaeeb298937231e580a75987cb8d2a6e2f8ac903848ea651f61ae36a159206051a7415df5e6053d470189ae9fe515f38318899203ee1a7811bca007fc71408007d800567fffe7fffa80002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11462023400) (instOfNatNat (nat_lit 11462023400))) (@OfNat.ofNat Nat (nat_lit 11463800520) (instOfNatNat (nat_lit 11463800520))) (@OfNat.ofNat Nat (nat_lit 906027037624293084982137863286248716052492250426579996330622725046528453176855218681899841230665938113241464283531184260787510278427884283986524171217537297744966248797487794730228332336937507115956698674886048008391875753848666923875891835254752431066517019114302816281510473930236334667494352358748252302598039711353758929548013900167859928065970400406029652781324505357350764990019961197708193232354564679796195177065918087845187061223328758854452652558712559998502312749366015842299553924238166863994057857229400223742897340783888608685015191669599121057787487359804522505651581017453388014382308111209353481507467162788388105699572499714362935415038293278670800943641482269226087887671074452440340929941181094847437455264639833397760899431555395054295124874618961503327541137163271893089343975758351781437599694781325843574900884703556885439423115885376447326288760516757968846183476549944442572683017857415124480287118601254050729364396125849444433484310637911433245604737529716696780150892269774270036269162984301078371902187823483017134768764211364455727747655037415932262050320655576220473585683317465685559633956267884476502581930675754052197338771740454096741926244270360400236445435658430015799331278048124526154848785407769561505157926840680201352096286776177992802115798570092893535045467626751986611132473463855406567403293417987094267538305548785482422378391137451495123343297262130582943691978791023163788042877200696332127717797119232736129469989485621720748411595976849103323193498376795835736342880052590928970938092557348291412174819632474658237949885235980862049976255683194133771900134562653565923301771711650161159729508649833411588297208442631134489337276615698740019776907429248812978698832651889882445151018392567715242903347120938825812685457595565000576909551704100959354613574011360411527962364293649923243723754055083098468333011373885675940387585537716519512885549291494302432797275046148479733028998930893122483252687544042057357566628793199538454474561017918466404357760971197674721558913532201502492138571725796440771227034940790671348574167500248025252889990015864171282710422240100146939981600173330658006727857527219259022976482329081646312044704279095658511386255836484378199010333102765371329279684107552915401374958062315102297571633798350822880423543030123578876414435903603450469624101879975597242131185618223655518027503844703468731349647644528027667896529811235159825230188468939288790872868406147629181012874365337608170729855325912752151189991102243421887552170004516811812960816021083681440994646115469736425980958218857901215022078769000222055389754886708747023501641999513525351756372454765942063347763252679389030061786982550876556129878553590660867457826896272722539634157323489199169190804648568725118657807349293125434997880409299787474449678562687653544011274190192206029495720938740437519942342432506284343920109379213253209381614269331341132711981467684900885681852053052660917591395245621775955497877409335024329676443334674873564285139673844095182218164626682625429148451739989934891233417065086520975337778062256552271555041693784934695689289805321216429351291718002563960557630404150459498671583820737809971407404646339041587045489408811691817481564534772000423071818609820920398785511851287100453215231027575655633160147365259434120020271385341058587512613937941288833518731031936839732852197003604961684026481313764757399531932576719233089799771133588134094151933764221455141732445247663569725403259832488915933781487775805792272688847869859460292473668651082707251251094863861407325283504081594784353051359347353693630133874396906989342224602468396209606821724526819372653345368391575362344651489451464269193779430610182542260665921830914) (instOfNatNat (nat_lit 906027037624293084982137863286248716052492250426579996330622725046528453176855218681899841230665938113241464283531184260787510278427884283986524171217537297744966248797487794730228332336937507115956698674886048008391875753848666923875891835254752431066517019114302816281510473930236334667494352358748252302598039711353758929548013900167859928065970400406029652781324505357350764990019961197708193232354564679796195177065918087845187061223328758854452652558712559998502312749366015842299553924238166863994057857229400223742897340783888608685015191669599121057787487359804522505651581017453388014382308111209353481507467162788388105699572499714362935415038293278670800943641482269226087887671074452440340929941181094847437455264639833397760899431555395054295124874618961503327541137163271893089343975758351781437599694781325843574900884703556885439423115885376447326288760516757968846183476549944442572683017857415124480287118601254050729364396125849444433484310637911433245604737529716696780150892269774270036269162984301078371902187823483017134768764211364455727747655037415932262050320655576220473585683317465685559633956267884476502581930675754052197338771740454096741926244270360400236445435658430015799331278048124526154848785407769561505157926840680201352096286776177992802115798570092893535045467626751986611132473463855406567403293417987094267538305548785482422378391137451495123343297262130582943691978791023163788042877200696332127717797119232736129469989485621720748411595976849103323193498376795835736342880052590928970938092557348291412174819632474658237949885235980862049976255683194133771900134562653565923301771711650161159729508649833411588297208442631134489337276615698740019776907429248812978698832651889882445151018392567715242903347120938825812685457595565000576909551704100959354613574011360411527962364293649923243723754055083098468333011373885675940387585537716519512885549291494302432797275046148479733028998930893122483252687544042057357566628793199538454474561017918466404357760971197674721558913532201502492138571725796440771227034940790671348574167500248025252889990015864171282710422240100146939981600173330658006727857527219259022976482329081646312044704279095658511386255836484378199010333102765371329279684107552915401374958062315102297571633798350822880423543030123578876414435903603450469624101879975597242131185618223655518027503844703468731349647644528027667896529811235159825230188468939288790872868406147629181012874365337608170729855325912752151189991102243421887552170004516811812960816021083681440994646115469736425980958218857901215022078769000222055389754886708747023501641999513525351756372454765942063347763252679389030061786982550876556129878553590660867457826896272722539634157323489199169190804648568725118657807349293125434997880409299787474449678562687653544011274190192206029495720938740437519942342432506284343920109379213253209381614269331341132711981467684900885681852053052660917591395245621775955497877409335024329676443334674873564285139673844095182218164626682625429148451739989934891233417065086520975337778062256552271555041693784934695689289805321216429351291718002563960557630404150459498671583820737809971407404646339041587045489408811691817481564534772000423071818609820920398785511851287100453215231027575655633160147365259434120020271385341058587512613937941288833518731031936839732852197003604961684026481313764757399531932576719233089799771133588134094151933764221455141732445247663569725403259832488915933781487775805792272688847869859460292473668651082707251251094863861407325283504081594784353051359347353693630133874396906989342224602468396209606821724526819372653345368391575362344651489451464269193779430610182542260665921830914)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece337_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece337_q852_oai
