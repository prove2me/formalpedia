-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece346_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:11.516483+00:00
-- url     : https://prove2.me/submissions/f3e4db96-3175-47b8-8300-e7fe15e25423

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
private theorem piece346_q852_oai : Chunk 11479085496 11482719288 :=
  certify 0x15f79de223fa0ad4e622809bc930e5736f51fd7c502a3dbebf921d4914c1e380b1fcfe22e9c58f30ec50270864578d877f9a428a06ecce69321a925e91c3001642fdcbd8bed22f820400144000894661bb336b608be2e52406559cbf0a7558a0d8c6e68107a8a4ac6a46df2874c9034ea47e489da9fab867920417b633b7996b14d7d140cc8749ac9d7f394d6080f80721f27933990505c9027807784cb4394ea9949205720d07688acd00a531409499c374341c91e9ae280f11a3bace90bfe6244500c9153bd16b53e50458a00e417b4278a9c50c70408ecf5cdefe2f2cb68a281000ef000217f3d5cc13f69f19c97c903a4416d9f375dab77af9203d1e75fb16c470486b92405611f4d6432efeb8fa4e681840773d4d19ebc1ae7c90081824337a134534a369206769728f3c580f940332403d31a35c464ef6bf14e48112a16b786df098841c501beaf1c4d39ba55b49b25803193a2d6c34d39ede31c0da742da471759d0ab18e06b7dd18d60037af7e43010457f014f6864fb6a638023c97392cbadf40464501cf4026aae9a08e20d6380392e3cbf07c94524c10269754acfab73822982048d6fbfc2f2d033fa7140ced84e5bfda6587418604be760371fcbb9aebd1404641ba1e6208d6bf6860050e8053b20ae30c031401151208ce2458ee4ca2800e82c6e3971e9c8ec1025871650da130763761809b3bca4fe9750c6ec03d015ee6aa93a3a1e080e972cd57433911eafc05aa81f3671925a517628057e40743086946d5f0c02d36e0df529da0c8f8601563209c9b2360198c303fb84a1d39bb62b72060da3570a1d26f4adc302001ee0003cb3e0b9637c6b019c709203fcf4241baed6bc1bc3240253eb80b78dc79a3b38e049489849775a11e899c702573763cbb0925ef86638161fe469badb0156f5c5032fcc7ea7c226a43ee8a02b2becdc696253247314007b1f2a924d4a59de0803be9cef29956d670c1017f763125fe778b3f82034739e3d99c3503cf4082ee1eea35b330f7606855cc39653a57b8bf036e1c52c96988b02df81000fd0001c2905f36ca6b0adc15bf2c084b430e3efa809b40be481cab61c4e97fb55dcdf4900e4e9807f75b9f04d26658090622599f4a73b110b72c065b0c7f697645bb6e3796024cd8351e66be7501040532585c00fef907527e48100935074dd9202e9dfc9018181829f7d6a5357a0c913c900e2731b28db2d6bee123817fbbf014e14bdd09ec5025f8ef48eec5043c078a03989069d7661ef9b0ef2405857c65069d60a32b86008faea58f2d146c5fb14001d4c73bf0ef0d2b186065479c0e65f924c8b43030afeceb1d46fddd798a00fa160f51124e5a3e3140c44ba3fb01f4d7d75860618520a8596859ae40985597f8d0a85a318e280d0cbc274d8b22adc094a9602cf130a9981860174696f8b6cab5f89c3030d8cc7945dd1e6dd8189af0e0980a655aaf0c08008180027800138000d80002800008000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11479085496) (instOfNatNat (nat_lit 11479085496))) (@OfNat.ofNat Nat (nat_lit 11482719288) (instOfNatNat (nat_lit 11482719288))) (@OfNat.ofNat Nat (nat_lit 209632584604932800493529875730647824157375450614718229105820604009779225868332848784282600586094265648080099732355724293293124638271049387491111433365380029157272816435045986247678736852655521486594060458980277861255762771617125964148665186900615673294672317602244175398167743911228063133339993721582868594065466929204896969172069929364536603348506922864850436343028567396373606204280371529094526304636704918515516871602140580818884743868248567006073503246360692688131687471320257294060149473066289636050061611435190573655840605806098871689787133864108008023560871696965726221120019980566643498665295838525997410416527624007722783975621052926750396654502995083301634399550173993271310760285185582727913602750720675542157853037954698062045669620156756197009903334412022833506295726034660334890863546818512678597740033314930317839967850885430897924677879006960964479190050550759240992302940906241764268829308447832741895958567839222640277088292328460203950650508918122810333629039474351047962850543022110689218748237001065844937910794480580594583547221220396536795343520626286793536869699101297730928793617701258977900158903040570777788456569436785746186903057619157397072937982346284180450444402321278281078134143914262096709016764222746600766819426481115578172344780697969254958817559226785848804505047609630463042207347197290469095204583990880414613194899827566575337172711937973868598888250305762377103636063116258969627364788444052669761422692210144602541643352069649059257783140539627592648577223401958549832172128146093283297825851814682878216346685346435643386171514277910572298287696980752042502106905287183028902098643278974528113983224287691972194552314164778736220514344665168003813573038173165345895374075798400048782910966611127126148271370084753212527207190865564470089178103248736713897312198488240193404619202615408078537804264032730165582368040985720512663323514493920525955523739653917562974127117413467134566611510618643575128926423814766557897034977982155700939196951906527555891712059204661751029152204580061759435479580055804182731083078183600433713909196009816410618815878592170227309081342625067391769270905080993638400071366339509999113902339561724154952294317400713689674517962245197720529919256731738458663909374529150436338185686165844408645599013225038596720891047915583393234660710607608001102320130006679759596341901669384193774687676257806736871689347053179980409851487021773111510621815484908565114941270579280644852972737044299257172591843116437908571186727702991499467227194607036094273028085477386741006171898677693054904769851162626) (instOfNatNat (nat_lit 209632584604932800493529875730647824157375450614718229105820604009779225868332848784282600586094265648080099732355724293293124638271049387491111433365380029157272816435045986247678736852655521486594060458980277861255762771617125964148665186900615673294672317602244175398167743911228063133339993721582868594065466929204896969172069929364536603348506922864850436343028567396373606204280371529094526304636704918515516871602140580818884743868248567006073503246360692688131687471320257294060149473066289636050061611435190573655840605806098871689787133864108008023560871696965726221120019980566643498665295838525997410416527624007722783975621052926750396654502995083301634399550173993271310760285185582727913602750720675542157853037954698062045669620156756197009903334412022833506295726034660334890863546818512678597740033314930317839967850885430897924677879006960964479190050550759240992302940906241764268829308447832741895958567839222640277088292328460203950650508918122810333629039474351047962850543022110689218748237001065844937910794480580594583547221220396536795343520626286793536869699101297730928793617701258977900158903040570777788456569436785746186903057619157397072937982346284180450444402321278281078134143914262096709016764222746600766819426481115578172344780697969254958817559226785848804505047609630463042207347197290469095204583990880414613194899827566575337172711937973868598888250305762377103636063116258969627364788444052669761422692210144602541643352069649059257783140539627592648577223401958549832172128146093283297825851814682878216346685346435643386171514277910572298287696980752042502106905287183028902098643278974528113983224287691972194552314164778736220514344665168003813573038173165345895374075798400048782910966611127126148271370084753212527207190865564470089178103248736713897312198488240193404619202615408078537804264032730165582368040985720512663323514493920525955523739653917562974127117413467134566611510618643575128926423814766557897034977982155700939196951906527555891712059204661751029152204580061759435479580055804182731083078183600433713909196009816410618815878592170227309081342625067391769270905080993638400071366339509999113902339561724154952294317400713689674517962245197720529919256731738458663909374529150436338185686165844408645599013225038596720891047915583393234660710607608001102320130006679759596341901669384193774687676257806736871689347053179980409851487021773111510621815484908565114941270579280644852972737044299257172591843116437908571186727702991499467227194607036094273028085477386741006171898677693054904769851162626)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece346_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece346_q852_oai
