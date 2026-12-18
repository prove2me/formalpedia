-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece236_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:49.618469+00:00
-- url     : https://prove2.me/submissions/bde7d7c0-33d4-4cc0-8858-c5485317d03d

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
private theorem piece236_q852_oai : Chunk 7564358980 7564949244 :=
  certify 0x7f929a1bf2521a7e1163814d763ab7efafb88a70c03610028d6970c6c6badf1a60574504fdeeb45d36e9166ae28f86686063f602781b0a17307991acd927a28d878ebc5d0e6181954c984148a60f750a5e8cc5b37975f9606ab41cb23d324e8a1c300a07a7e3be7ee25eac8385c6d81aa884c6416d7de2bcfd1df0b705f5919374ad47e981842cde822144bb74ad3746da711f0b97bda6802b69bd9f969af4c365384856c2b32081a09ec80693363708e22534f77de84524f43ba35e2619b742c803d49018d358c6ffd9f069368a04c72f417605233a45040cc41426dd61248e76011ff261d047a7d9874255440ef3cf94b3c57265d245c78757b632421fd985440a662362096255a1eec232fc750733d72f4b03eb000a3498a5971f4c74f43a64fc2f3d140babc1a608a4d48eabe027feb7f0e6d040f1434ca8e4e50cf1b5af57bd7da08e7dd5c020630efcc884e65dc2efcd31a7ba3d1b3c352091e1f7eae78066e50cac906c73bfd0c0e5ed34db84b6b005e81804617a547b839edd469b4f515c7ee8d84033355f9ff51416298b72f9e31816267d30370ab04941f54adb7180e1086b68e1f760632b3fd6edadc669292ef8ad8b4204df297e5957a0c6c1934049d14997f4475da7d34b4705ad411343c399be3799b973de139c5291c46521f6823e355040f97ff47fc54d569d8b770392bda946b1675f6517f97cee8b3c4647119487da08f8d54100dc0230e641370ffd3594f2af4ad1deff4625851625265312817b35528e35de99ae18a25532f4d034a336b21795a63ccb2d68b4a3760ea46dd1dbfb59978d5d1261bc30299ca6d1125aa78c96070035260ea4cda459040dc6d8813ee0d5714fd88192cd6564e9db45a50a78ccd3a52e47425dbf287306d101521d12e802446c59ef122cfbf791300cd9fe8c149d2d472deabc3541859cc76b7faf33cb4a77d654d5ab8eeeb98fa34b200911b167bc48b3edeec30095af7f673348f04ff228323cf45a74490e24474f7695bd5a352381e6ce4933b08aaccb6ef7a4b8b77153cc8fee0571267360546c80cc8075d904b8c6a0773f7425f8928e8d1c405e1e0e5cdf64728c987b3772cc89617a872ca4e3d9c4113a484ab9392581f7886ef269ae8cf7943bccfaef8c218205634f178c34273431434e96409ab28f7af25328d240efe9736cba16217b2a28056f85fb5a691fb390354926d279d5249b47e69ba0f9100d662edb33e166a0fcbb873e7c640cdd0e3f8ab8056f85fb5a691fb38ef81e050adbad62b4aec935a6281e47d98e1c1d7c58a4810e61bdfa349b0e0767e409368a1c467ba88de6c735a10ef229d810e61bdfa349aae0796b014a3fc45b66a7fad0ab4545f0db5fb054de45996aa81c0fdb7c27e377ba8f3a889217984d992938e9af59c28d404709a0dc82d17b0e90df3c064515f4c64cb95bdbbe4807f9c60b35b640ef6fc503d50038d4e17d014df81d4128885c95dacbf66829e59a953bf4c97d04b76f5db07769de7c56597de513396450956403e13044da227e21c7982cef2597c86f4bdd5a8d1aa1b8f0a7025e801644cc344ce7d370dd81a29526d10342f97b8369a9769be8a6331a1ad3e0502383cfe7c07df17c33a494aa14c2d6d67397c9f5e53c31c0dd9ccd1d1f6d663ddfd52b3de507406564982f98295074be748407321fc957992e71eebc902e3f670b135515ef473ff69c31c10c111603253605c1cb2c7777219c4dfb8ed3255fb55c70361c8572cf55923c28932c996df2c8317ad9a7fd69a53dc84ade6408cd568f8a529b31b74b224dac719640f8e789fcbcf098c83e93ae10194679e16882dbf2b01059c78cebe28e9c8200039fffff4adad16c6cd4a22fd8a01b66e25050519998814cb03f0e978c30cd430346b920306bb62a0380e61c6324b023ab1fe2bead5b5366180f29448f23fd90133bc32c059977efdaa4360a973396018d4e4b2d6e3b20a8af2406b3634cea761840195648041ecca73fd0256d7b4502c4010a0bedfaa26c18a048580cb39155ee9bd77cb0193a201c0e81c092bf7e580b75151aa68875fb188c900b3146dfd6f38873592381c144a1a5de1a6c0da71c07184aeb247e7f012e080f23b7d82798b8305ce49006964389e96b92510c8a03f018a949ebedb047914091337b0c5e239eae6e28154f3e36be89c105c9450179fd5766c12f0123d8a018ad9be205306f33b019efdcf4a674165dd98a064912e189dc190907040b809550f5ee41b84e081c99d05d7209cdd1630c055926a84f16aae0178603d317ba173468c1f243035fa0e2a330919bcd2180e7fe8aee5e235643d030f13a30e8ed32ed982032afce632c2114efb0403564dc9f027ab2c07e05878656b3d9915317040f30aaded7d4ca9e97e05be720263b3fb6b80c44b038250419f7d8e8e8a039203bb6d6559fb9f18663653405f54c254bcd6e89d7e03c52049597a9810ef40641719419ee1a352bd9960128df521286a9fc4f40159154e57461b9f5658e0446725cbb94b89a2f408b6200e8f8915e07a72f9705ec7e2d40ea4da73cf7bd0a9cf78e07cf429651bf117079f140298800ace447f485086013c247862310dcee404cc8a854707bd9187fc7aaae0576269eb8a6cd19bafe7be76608a713465926380a86afa39672834e619ab7d5028162ffbb4c523cdd7d877896f7c6c4a6052450154f59b70e6cde4dd780c1aa071a39aa1de5f6dae3e800c2800337fffe7fffb800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7564358980) (instOfNatNat (nat_lit 7564358980))) (@OfNat.ofNat Nat (nat_lit 7564949244) (instOfNatNat (nat_lit 7564949244))) (@OfNat.ofNat Nat (nat_lit 440280740236460655994044445149676065007392094567619292598634144069011368273389862414063653214427942678162970653018903572529524973555268163795125092462079153019259517739575861042714905576056286437065672580820856626199556427514579563866540265914307854188741143083718751885069052863411943678535864618333319693740647513656037531599836481190562737823027781029343441655845652311864775820690814499649957168879738033164574050449646862331491824201648816615919293985039138620792594329870614029255244514882025244229039755374553994721126896813333943981423138806893684680654581794415110945910771364581448234565685987011735784223040057096403910620194160287293930578204149140240093574426846893972985256125405151665181019091531878353221192249743956374033616584614803920005816456078277008794666045063064640206974181191566296566725525153949307720530786886702379680578191962583004042995681688549057170601610114033455372091165404038931320580621608451013701739005157617803224516727066892192722389565513866680128308031657711114831978223002868191417057595363132604637812727558270426627771070872426344215769895524860655974316427169297403969193831825906656264345439442413179330066502601545468189020031407982323759911938386890276002997764434219799005258596408794509448793983902495548356621441506677503005771785186521640323919906934664334761413983722066132821873417024535772400766185773526670742821130444502197759940496854973849388161013936278392706887436712387206867428615041332986633178293608881789735936208490108198721106012487950450917983285543353850048695671737444668704768116354076571056879659025800254175702581306409298296517328584004416549826779988150994808070515483709729170690931729088056070915705977379485687502179860807274443731966503538595633486978936811971281115523915815779664625812590423691255754601587460801424891406776536345467545411783873998509961678470673364710178606588564318771016019069234270836190298035934331946346995298755583916070973878320402561035979420646539403843507012436814968507961848301724272607710892888522512830686039045196322198188984283954192718631539714312244292271073887208182785322388457024445490832600641627225930100237091454180320016654183327687426467939390123833789695593410464025285384572302635685557358732500196794272342951639800651649792710316829902271220029081222642941768916464093885959016974711566519020477731609962448190253187238995084842151309609773277478202893816276014310808636942663450497355319794631167716987821480063734062078733767747551930263195072423801388133635672088123701944505914445833595895881680862006748481759865222178471712728227425595848034126934522480669259238151441520655266789289048318989996714828371848032419433840750038239187455122737817375238805168563722856789071022929629660313170427229369766421973066403322112175803741539459723696095604500045350366694196763362031418156018419521054491227386189354736778456678809288787983805040943746981875094402858944263577520140157421633930587840059467251284110031115249889867596170971778443939954040059523267829612284998488084329649965000270287676515476490899017759385862505864556976033245342486418985671260393851865637368866080702237675302741852529651916378923556688383600180341036843148561469917422216840125781083211425260869001289663096259782338242001194162658171554089388254594010564895628177032587807654427186839934009272916288445504976230467050181113793497578544917092544074804017779514944416896670577655841023618249460617919091893453699715611781139664971885115692801243533245180539066433122153851918772827130431481207180260256070452086112538494264761062810550917159225883755834028322530909842250108139100531435512490477557096195992037396603660102567435673656617542154119343227957235320306129903699305989786217592904486220238872937700836860616899000704639624553390584604361450317625475033352788013281461470633488327844280865459957173062927120607747637924547161595018557374803952354327009933335825302646361084382487413831650342195629160861692533910808081779033594494651401630694082154772669194592321422763662364970417664955698059522793903569330107790450452584808465998823240397731005466253271345042917613818317746917170499002854419319302123611292444503749521503397494742255117214871882662840633375772356153366425698929620261921800999482195418016979665739055832535152180017119583531406669733157022824921824204085351946250499058468720186851457728345935126331937921500851695983433863097889710547903636128022264606197921742411946922780606100230456302477718582876846454102399036354696733311822055007881553036536940961089000782405948552654837120936415466551636337708412434574468436462159913103080943549350414442011258410506235865077301876679597381166424300050316679548324229718364198167791227396035511562126086916878750770836955704328193) (instOfNatNat (nat_lit 440280740236460655994044445149676065007392094567619292598634144069011368273389862414063653214427942678162970653018903572529524973555268163795125092462079153019259517739575861042714905576056286437065672580820856626199556427514579563866540265914307854188741143083718751885069052863411943678535864618333319693740647513656037531599836481190562737823027781029343441655845652311864775820690814499649957168879738033164574050449646862331491824201648816615919293985039138620792594329870614029255244514882025244229039755374553994721126896813333943981423138806893684680654581794415110945910771364581448234565685987011735784223040057096403910620194160287293930578204149140240093574426846893972985256125405151665181019091531878353221192249743956374033616584614803920005816456078277008794666045063064640206974181191566296566725525153949307720530786886702379680578191962583004042995681688549057170601610114033455372091165404038931320580621608451013701739005157617803224516727066892192722389565513866680128308031657711114831978223002868191417057595363132604637812727558270426627771070872426344215769895524860655974316427169297403969193831825906656264345439442413179330066502601545468189020031407982323759911938386890276002997764434219799005258596408794509448793983902495548356621441506677503005771785186521640323919906934664334761413983722066132821873417024535772400766185773526670742821130444502197759940496854973849388161013936278392706887436712387206867428615041332986633178293608881789735936208490108198721106012487950450917983285543353850048695671737444668704768116354076571056879659025800254175702581306409298296517328584004416549826779988150994808070515483709729170690931729088056070915705977379485687502179860807274443731966503538595633486978936811971281115523915815779664625812590423691255754601587460801424891406776536345467545411783873998509961678470673364710178606588564318771016019069234270836190298035934331946346995298755583916070973878320402561035979420646539403843507012436814968507961848301724272607710892888522512830686039045196322198188984283954192718631539714312244292271073887208182785322388457024445490832600641627225930100237091454180320016654183327687426467939390123833789695593410464025285384572302635685557358732500196794272342951639800651649792710316829902271220029081222642941768916464093885959016974711566519020477731609962448190253187238995084842151309609773277478202893816276014310808636942663450497355319794631167716987821480063734062078733767747551930263195072423801388133635672088123701944505914445833595895881680862006748481759865222178471712728227425595848034126934522480669259238151441520655266789289048318989996714828371848032419433840750038239187455122737817375238805168563722856789071022929629660313170427229369766421973066403322112175803741539459723696095604500045350366694196763362031418156018419521054491227386189354736778456678809288787983805040943746981875094402858944263577520140157421633930587840059467251284110031115249889867596170971778443939954040059523267829612284998488084329649965000270287676515476490899017759385862505864556976033245342486418985671260393851865637368866080702237675302741852529651916378923556688383600180341036843148561469917422216840125781083211425260869001289663096259782338242001194162658171554089388254594010564895628177032587807654427186839934009272916288445504976230467050181113793497578544917092544074804017779514944416896670577655841023618249460617919091893453699715611781139664971885115692801243533245180539066433122153851918772827130431481207180260256070452086112538494264761062810550917159225883755834028322530909842250108139100531435512490477557096195992037396603660102567435673656617542154119343227957235320306129903699305989786217592904486220238872937700836860616899000704639624553390584604361450317625475033352788013281461470633488327844280865459957173062927120607747637924547161595018557374803952354327009933335825302646361084382487413831650342195629160861692533910808081779033594494651401630694082154772669194592321422763662364970417664955698059522793903569330107790450452584808465998823240397731005466253271345042917613818317746917170499002854419319302123611292444503749521503397494742255117214871882662840633375772356153366425698929620261921800999482195418016979665739055832535152180017119583531406669733157022824921824204085351946250499058468720186851457728345935126331937921500851695983433863097889710547903636128022264606197921742411946922780606100230456302477718582876846454102399036354696733311822055007881553036536940961089000782405948552654837120936415466551636337708412434574468436462159913103080943549350414442011258410506235865077301876679597381166424300050316679548324229718364198167791227396035511562126086916878750770836955704328193)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece236_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece236_q852_oai
