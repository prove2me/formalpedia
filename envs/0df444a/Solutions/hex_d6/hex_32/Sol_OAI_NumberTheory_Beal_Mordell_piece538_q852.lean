-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece538_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:44:00.610562+00:00
-- url     : https://prove2.me/submissions/0700e816-d633-4630-9265-9e45a57750bb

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
private theorem piece538_q852_oai : Chunk 23302037340 23309256092 :=
  certify 0x242fc1f2ee17497dc06c900ad4579a5cde107dd809b7623824a1be1f8f99cd0033726a4a0e85d975bb52b24f2b21c82530c05a2697f2898acecf7e00cc75e7f315e2f86bf0382bce69803755db80512b934ab9c32f577c503cd303512b6959a927eb8c2f17a6cdb22c7014f81e0aa1c140e9df808ec6aebf6e931e509d8ed1023bb7f4234b559ac0004bfffcc001c3fffb6064b5e47106ee22af3cb01a6ad6bad6b19ce577f65803e4df9350bde9536b712c0ccc6b993427913ac778e01463b0e6caac1bf977e4b03749cd4f38cc446ab48a0258ad9a00a98529d71b240e7787ec0cc02b262686043025ada6e20c5d796b240cdd99919458d966ba86062556178a46f51fd6b140077b9145347f619aa22804148d2c6d120b5b3f0c0892a6e02f1c2e6c4d2281852950e8fa9f9ece84500f31372c7990036a0b8a00709e16214be4031d114011e8a4fffdcb71fc2081b4c0c2b1264a9cbb70c0a72b1e81b4dfe87f7e06f332abbbb7bc10bb0390be99e048db26938201e839e8f4c925905322c4f00e07dde95345546a01c0fbbd2a68aa8d40aca4433da551937fe6648150b41f27b9d2ff33d008e810c4a60e0b2a7a04bea06cf5f1be0edb7140c0d4aace3b651fc1e8062604f3a9762fcf7d0c0b7d4a7f5f678bda81dbe14bf63cbe9aa05c5001a40c5b86db87f7205998a1d0dafda2abe7140e577703202d1477778603830136982d427061169fe87a381d4e1c601f74d0cf031aca73e18359116ce8a063ab72d83606137d377734048fea7eea31a3516fb8a12ae00e0b47983f461eb6f0d435857c07f3f11796380a85166eff6c061d8ba6ff4c0c38fe6c112b83da72e1501d616337dc00f450015cf83b9fa9118dd81acf3c19d3b3f4e0d34c0d08847b75bd263cb50d99419ed100725f1771c8dd76ffe2b8749cda10baf3b1c01e03c3a255fed87de818566256f9666a7fdb5493972fa15265096d4cf74eb7d6a08b377640205665e8ec2d5006c0ce0845fed61dc48bdd11a4e7dd7f3040296748ffa4cb1381e8036f36135c5c5b609645018aeb3d8c445af0c7a064754aa6599e828e0296ce36a0fd220943be9dfb615081d4a40481ea03bff3bce55006a42cb5e28657744c1b936f54f80acfb24900f6e7b44e1a32f2b3820635636874085201e7cb240c8e1db523282adb16e9a61e83027d5093109539c45a4dd538ed92fdefcbb5c700aa05052f7f5853a232ea000d9fffd2000d1fffc7cbc0c9b1a49974c1bae580300d622f49774fbe471c0d2ad31f090442f1006e48000d83ad1652a5cd33ec903459905809393c3fd0e380ba94cd06c84eafb0c10305b83693e428c4bb7b6581cddc7157db2d03528b1c02f15c544d21999a7fee48094843b78b991fd239c501f09a9be5a7dfc55816381168e99135039c787f71c0a15f083af260eb837e05eee94fea698c00d7040347dbf196369fe01618e0154e3b495a12a605bf034cec19ed2d7c160182002643dea99a95fb7030a40f11a0db887f8e18029c21c5a34fd51cbd00c3e392010ea0ee2298a065ca9b9e8a7478d37040e665e064484be51262b9600187b592280e70556372405e3747d52e75fdade81cccfad2563ec25eeacc901f21d1a9cef70d98193c12230401d7d17b71c020257800d16716607f0daa5f1be34724bf00f0279e37e5ba894afeefa20604f48ee7c8bc2d3ed7de22b84416ec684e280aef213d3b41b9023f032c0f7fba42d98fed36de8d94e11a6a1d80e47a17340fc80c6330d59b8636081c044e587480a78197f3cd036333d11c6fc9b6055441f1b026fccc2f8544986780607bb11e775aecd5983f443d9200d8f7f11d5edafb6f791834be7c0bcf9f7d033a0f8388b9cd521af35aefdc3ed4f23e7a063a50b212ab3da601f10c534135d6f5baf560528066a02b5df36181a09b1e2f0f1fc49c3a1dfc0d2e0c020d3cde0745d916df8796343ae4f1f77cbb140deac60de107309e9b47c4b6c06611c141b12113f12d012ec5441768331413f7424dee8803ed114b0ad7e9b2ebf800337fff5800017fffb80006800048000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23302037340) (instOfNatNat (nat_lit 23302037340))) (@OfNat.ofNat Nat (nat_lit 23309256092) (instOfNatNat (nat_lit 23309256092))) (@OfNat.ofNat Nat (nat_lit 11453448788651263118105942932672901484812955424350159884831923414604855745479098372699119494696440730506179880227770820194300988000820381170779657690140227486211655864799506797866705431751335629220587664905161710820513840810935918969659212795763456835682303510071820783760392487536355562448138039138971089864259590994727825359089979016661735662742506264377898546214400728582497507806494224808267201929683555397530591020229945024952503346278824507325384584645445718480366780257542436305258589230899632335927704157333285133549763827726544814318206843377988113478647033643506887068886177332642949537949103526169988304437984008007164612867001719041322043969906654623591175413735230542895492766878822319410394542897910724097394066793155653193863735255235488612036013927105243081753186937581538624241828526438415560245107061623427143568875807346227245539739160283580756992696545001061872035915601415150374796641463631995333626974886151960462937765494235659596213764935432076139540130046254169875149135975805160414252473822080739038444842537746575016992243371109406677498455666035622448539020212900322190149302470851084456442990036075918215742942486461319715118702686925005217281328400367581281219021812058213899478805848060830341651038128299780602635127376774745337368435058405627918465594411929161612585313725132869810458445547348701297115381785135791135613971415594356819320982150239241030246054595672296543117991195804296821444999537901017901848456267833196448561031031023440157952029055814288900663025499385709365992136817890143101224808939471496628964366426764909150005129988245924731816867147589246616117478681040072350603787893502979495787639064835293927026665123658536903353849904463903995241959284816954233235951914067028773958510736315690503902357163467265475403986213342564278995032527011755315334769308939768685841318073163260004294830717621146291909376192136343656987731442983231031329230003772347651168523358470608342114756320619258067109794059329572899215161331650322670384150389855320095142976720041122306283973671430255806470706796436420194606859461079573476687148877322398906523072390828576532387940626247138033530764015638238852609751206625596638477657730525939924026692972039467225923855786064370662270015534552266897775915602389913358424257414766218586811776264238655950840207347097982966513992746953473863689867247585696068739628892838872060242666801692730174934362561662258217505280980614776454458725487498460337249211479840608632103526297941266375124016557544417579258141558862387933938617592328870679520646985397228518860395508852383227718465319270780659558802457261879188219549639010730782274507977777087802845229782482504123603330867659931866442771149127736485939529906004523693732502021171953715223412647916308889918683647330958254875871382206026220548817205778675065722523134895040248463320403025452760216444210870326196110285747933792615891859062795884918466514174260510598571545874905927205777605728553900622893140572896950542940757605083084661867807125252773076350468460874602128064769695198766588404393812867891417349835219096081198230828056312664240982902818704294892727996185448150615796260283172681084975026234545778283145836331490960846357362752443683692476819397213951095025197785041026908184083359073561403498687421287714489511803158487507148049305216721346286021232544852844752251747280032562710110083902855344708380749103873129975547602829725917869599083165961418484144765358333581841533663400604746609722588752499190984407680817091384805903331891235692464966592295944582931885420796164735407921112285189) (instOfNatNat (nat_lit 11453448788651263118105942932672901484812955424350159884831923414604855745479098372699119494696440730506179880227770820194300988000820381170779657690140227486211655864799506797866705431751335629220587664905161710820513840810935918969659212795763456835682303510071820783760392487536355562448138039138971089864259590994727825359089979016661735662742506264377898546214400728582497507806494224808267201929683555397530591020229945024952503346278824507325384584645445718480366780257542436305258589230899632335927704157333285133549763827726544814318206843377988113478647033643506887068886177332642949537949103526169988304437984008007164612867001719041322043969906654623591175413735230542895492766878822319410394542897910724097394066793155653193863735255235488612036013927105243081753186937581538624241828526438415560245107061623427143568875807346227245539739160283580756992696545001061872035915601415150374796641463631995333626974886151960462937765494235659596213764935432076139540130046254169875149135975805160414252473822080739038444842537746575016992243371109406677498455666035622448539020212900322190149302470851084456442990036075918215742942486461319715118702686925005217281328400367581281219021812058213899478805848060830341651038128299780602635127376774745337368435058405627918465594411929161612585313725132869810458445547348701297115381785135791135613971415594356819320982150239241030246054595672296543117991195804296821444999537901017901848456267833196448561031031023440157952029055814288900663025499385709365992136817890143101224808939471496628964366426764909150005129988245924731816867147589246616117478681040072350603787893502979495787639064835293927026665123658536903353849904463903995241959284816954233235951914067028773958510736315690503902357163467265475403986213342564278995032527011755315334769308939768685841318073163260004294830717621146291909376192136343656987731442983231031329230003772347651168523358470608342114756320619258067109794059329572899215161331650322670384150389855320095142976720041122306283973671430255806470706796436420194606859461079573476687148877322398906523072390828576532387940626247138033530764015638238852609751206625596638477657730525939924026692972039467225923855786064370662270015534552266897775915602389913358424257414766218586811776264238655950840207347097982966513992746953473863689867247585696068739628892838872060242666801692730174934362561662258217505280980614776454458725487498460337249211479840608632103526297941266375124016557544417579258141558862387933938617592328870679520646985397228518860395508852383227718465319270780659558802457261879188219549639010730782274507977777087802845229782482504123603330867659931866442771149127736485939529906004523693732502021171953715223412647916308889918683647330958254875871382206026220548817205778675065722523134895040248463320403025452760216444210870326196110285747933792615891859062795884918466514174260510598571545874905927205777605728553900622893140572896950542940757605083084661867807125252773076350468460874602128064769695198766588404393812867891417349835219096081198230828056312664240982902818704294892727996185448150615796260283172681084975026234545778283145836331490960846357362752443683692476819397213951095025197785041026908184083359073561403498687421287714489511803158487507148049305216721346286021232544852844752251747280032562710110083902855344708380749103873129975547602829725917869599083165961418484144765358333581841533663400604746609722588752499190984407680817091384805903331891235692464966592295944582931885420796164735407921112285189)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece538_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece538_q852_oai
