-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece651_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:50.263848+00:00
-- url     : https://prove2.me/submissions/16d23759-df28-47bc-aab6-816177e4775b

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
private theorem piece651_q852_oai : Chunk 34973331201 34997622036 :=
  certify 0x74ba5781dac80c67ae181af7902abb41dab81f0c0c11a98ccef26fc6650989e000fb062c42777662b04021584ce3510ff87cf86019b2c1ba8da119b7005f160ec650a118230a3804f392093331b74eec0800147fff3a061359a789452b59a2818cda8b5ee0da3afa2c50359de2d54500e3bd2aa38069f97ce57bc6f1273c5020b4ac064dd919583e8a06b44c401ea9026e45040339f7a50aab971ce1a281a642e2d982f82c71231c0193ad389cf78aadfe8602df19fd46c96fa087040074f0dd082bde1ec93196065bf028d9408d0566852401bb2533543aa29a81d621c1c1b4940fed451c02045e55ba69199b3858e00ff6ec9b353c33ee400c15171722bccee9e810003efffe1898d5ef62982341db3d2c0152eb61d7f7ca65b4860170afb1be4edd56c7040dd21c474c1f5b060838e00576fbd4b582a8b1ed140389bda6f2d8cb38112b9600331fe55d79e6cdebf0200075fffb8b9ff70d9f07b451223a580737b626658d5147dedd2c0235e8792e5cbf1eee86037b9d503f49b1221d4303d11e90db6197857982071fe3c772be427ab543004b04db3d3d78716d6181ed5cfd7195eac4d4d0c030e016999ee1049cda8e68006f9d2eb434ae3e4c1037d570478e0212d83929200f5b31938e416d113f006ff30adc1f9fa8a9f8100038fffd62ee690416a5cf802410358543a3106df05c26180273b0b9c67e15304051c03e19a28205f2d18f7f8e00ce1bbaef1754648c4300786ae0539d3c3d8c218100036fffd16dc7f0eccb8cb742f0c06ac92b905820bd616a8e033687c60eabb8d351cb24086cf104bd9a39a65be8e0744b13c0fdf459d8d430307c29d5cae5bf1d668a06230ecbe1cf5defccfd240a84251e2f3fe4cab9a28062ce6bf8943e0af930c017a0d8d4f29ef1ad7e06708ee167292cb437514002f15b3a708b67a060806b55e13861d3f4dc035aaf09c30e9fa6e01ad5784e1874fd37029d28c2b8d158b33858a02769aa4d5b435fb66d1403fd013d7b5884ccda628100034fffcc90a3bae1fa690d2e84503d314d102c4124ba9e6380c8ee9df57620d592f0c0c484f1db6466e4ad608064ada499349106a4b349014f1949d7f047eff3179204000cbfff1f20896f48d88b9cdd7c70032401b8085bb26d47592065ee20b6f504aa54d15240f1ac3dc2a4f82a0ea0810b0aea45a1d1a6cb4100dd314570a75f6d585a9206f190330aa7003a3434703409d8f285015b88561807726a452c40cd7d3f4500b0e5f563004b38123e3807437e6be910410dfd0c042067a785e88faaed78e04c57879cb60419b7030745829cefe200bde8a03c6731b578645361651403bb95ebb92116c0345e48067217458d0014a32c149010b97a96e6bde95ddee3801e266ebf5f9fc8a6d450200065fff80e47c0e83f5996a1aab9200ccc389589f8d85daf4703540807d8c405e471f19201a652229a82d20b814f2403c60b2cfd03b275dbd8e05ae45ec4da352f19bf021d0578ac405b81f218a06759ed67f95d7188fec7031522b8fac87f5298ff920138193dc512194bf77140b3a91f17710ee93f1628012755a8a4d30074fb9c90200065fff7ae4706123377d72aedf9206bc45e1c141a4d2d42d2408001980010800017fff680009800078000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 34973331201) (instOfNatNat (nat_lit 34973331201))) (@OfNat.ofNat Nat (nat_lit 34997622036) (instOfNatNat (nat_lit 34997622036))) (@OfNat.ofNat Nat (nat_lit 143672573416817689208230924054477445477649401731073439046477221348345655250425481069992369256546383846002270369071901221243380262717697805430353160951008209227393584293931807498239322876057047813518287964914738846384029543815298203100739872170645444301962963586903397744441704772860294596351928754440743201305392300029166292618695814282975573592686302888116234991039680409674302615482851670723877462644332027130334277676423523379902863872843598108384060788690527773179629737857581037372103443183667293621993585099306291899566435103111357074187176243828899970426165994965425146608935263609959110414389928356220712610209202502915721374735647262194859111955632656290511084250055915901886357787596964825902324910389412674742053602332843257701623129878488918863568479846096320863136207132035950574612867606344684236104272452281224204175762866834598533605736653488667216998420312407546192998006994551267062313110601832837170528053360438964559584460683056512472952682009461784523342706702754572727266883975005470252561850152727098751378509113219002870509259724010009970496607989190004169217566135996038392048925445769684015187802577781117121449694385015051690505569243797861118305220186598276406712670097068095261617963593161176618954045344380574474499997710031353219387556936538240330057843755993100540589354500796693462507767697677198158318813981348618857092119678332859150026402810959667445345044989901715436535373487708777887882607421168893801835145173930031242646894349242853774200280691453000924256152452271917766517376479651810222547518269217028676730297312068298863248156922379725304529983103164407043630048865069361015033253895523071837394177558914881170898062108745313786595986885999784837174164899844444396445822214282353098592189000565900795622230917287548741751758367819231628156804450447919552204199869425298394966019854268270914059980634023716678436951265272118087951484793134486421745917614521013848644044929737174790323095568536271050665665412202369692146381364240757561086272635880363726838663281716599684935138464777618285067671927502377202226658718601122990114408479148638888435146124087331488253615731865100001985992727174268384968957399530181292594102023926314449159271412238283202908767520846377388413163658895929109661658352908547514474368324497698870432529507578106992400703977491670178054672481913982867106465896242930641556016047968078587650811193995742328399235127387816235196563346071348421459370490288830147731330631764577450131662650717626549191553381326844204863017224024717226704041087566934425186009109179654373562890784335405859064079346022644594726872580396587921832710443927741077920843684379705179445482262782633096116550145792384884192458993853623425006497597517469523126146595752139465409779123686196868206630582696871059501952359066359405103182692750055741775285051162926870688432730852224145667129352) (instOfNatNat (nat_lit 143672573416817689208230924054477445477649401731073439046477221348345655250425481069992369256546383846002270369071901221243380262717697805430353160951008209227393584293931807498239322876057047813518287964914738846384029543815298203100739872170645444301962963586903397744441704772860294596351928754440743201305392300029166292618695814282975573592686302888116234991039680409674302615482851670723877462644332027130334277676423523379902863872843598108384060788690527773179629737857581037372103443183667293621993585099306291899566435103111357074187176243828899970426165994965425146608935263609959110414389928356220712610209202502915721374735647262194859111955632656290511084250055915901886357787596964825902324910389412674742053602332843257701623129878488918863568479846096320863136207132035950574612867606344684236104272452281224204175762866834598533605736653488667216998420312407546192998006994551267062313110601832837170528053360438964559584460683056512472952682009461784523342706702754572727266883975005470252561850152727098751378509113219002870509259724010009970496607989190004169217566135996038392048925445769684015187802577781117121449694385015051690505569243797861118305220186598276406712670097068095261617963593161176618954045344380574474499997710031353219387556936538240330057843755993100540589354500796693462507767697677198158318813981348618857092119678332859150026402810959667445345044989901715436535373487708777887882607421168893801835145173930031242646894349242853774200280691453000924256152452271917766517376479651810222547518269217028676730297312068298863248156922379725304529983103164407043630048865069361015033253895523071837394177558914881170898062108745313786595986885999784837174164899844444396445822214282353098592189000565900795622230917287548741751758367819231628156804450447919552204199869425298394966019854268270914059980634023716678436951265272118087951484793134486421745917614521013848644044929737174790323095568536271050665665412202369692146381364240757561086272635880363726838663281716599684935138464777618285067671927502377202226658718601122990114408479148638888435146124087331488253615731865100001985992727174268384968957399530181292594102023926314449159271412238283202908767520846377388413163658895929109661658352908547514474368324497698870432529507578106992400703977491670178054672481913982867106465896242930641556016047968078587650811193995742328399235127387816235196563346071348421459370490288830147731330631764577450131662650717626549191553381326844204863017224024717226704041087566934425186009109179654373562890784335405859064079346022644594726872580396587921832710443927741077920843684379705179445482262782633096116550145792384884192458993853623425006497597517469523126146595752139465409779123686196868206630582696871059501952359066359405103182692750055741775285051162926870688432730852224145667129352)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece651_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece651_q852_oai
