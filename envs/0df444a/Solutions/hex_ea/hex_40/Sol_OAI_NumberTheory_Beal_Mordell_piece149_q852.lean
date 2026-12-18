-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece149_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:42.293296+00:00
-- url     : https://prove2.me/submissions/93b80d22-bc86-4717-83ac-4367fc8109af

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
private theorem piece149_q852_oai : Chunk 3813444648 3813458236 :=
  certify 0x1a26d1d5b712b42cdb6280d56ed442b0659d67b6997d50276efff7830ba535d7a7d7fc7962a345e7a9d1c04af4b3ffd4d83709e80be80e941ab5e6f1d7cc3f35901da3f896f59b619b7d28cde68116eea6d8758cd02d4865ef48085d5c06180c4624c42a3cd1b1fec21b3d903b0c493e6fd82969ee7324cb76795890650407449a5d0ed09f656a080d1de5603dba1dd15a54f51025ce406f15e53f9b7b7abbe0e2eb8b150f168cd0218a6712baf47025a618109a5bb8a7eaa6ae0aed2c0ab5eef155c386691e080d585d9d1e624fae004796d50008ec230fcd025975b3d809556f7f6f8ecd1c094ea88f9c1e69e5da081433829509c959233bdc902fb0bc0561244ab91f80c84cb562e87d4836545005dbf86291a35fe72032323e5e036fb2949ee4d4402f063c0fac9471804ccba1dde165ad70c0e0c5e88fa927e711e80c978454a65bbed94d630d10338c0e4df0becd9712d0be9db9a49d1c55d490366884adb5a82909d80b64cbb0fbfea8d0f28d2c08ba29cc84634986d2be55c017449fdc36b1c0e2da0b8fe9328c37603455c48d9fa7fc938b6a744088fb5d65c7e8565bc23b5a681e394bff6d1406627ca273f3d85a63fb83eac812cff2a320c797cdbf834b5fcef82e1902d8603203b171492efae3f9b85b7640cee89085a1955f57f4057c75949807dc15340c3d009c9e95a89cae86047d7a44cda9db937018b0761187c6d796d9ba5814bbffbc36ef4bb5993a1cb99aa68a5e7e02d389de1427f7cbf1dd7d4407b4e767d0d1d29a7796ff549de2c79517ae5f3c09edb5c9ecfdb9749138e06f03fa734afa533cf405fba782d1ceccadf1819a88068c21082f0f8b0e9af5edfa87c3f41759ed9a05f7e16ac1f02b30f467bad38ba4717a26a4810f342a77ef3166e4d0c0a5abc5f17a8a99a80c071c4cfff568db480b4d0296af17c5ea2a669c3544cf22720942a734302d6e478586935d69b97ac6fd8e0f09f54902e1bf2279bc5b75ee6180d87415a1190848be273cebd902884d4259ea38a01d78b4cb538517f04160420cd03773b6dc4756176ad393d3782538e7893c503bcfd8b231496cd6c91289f2dc383f7d4b033d170fc1c34d4519a1816059e770d6d204dc05bfa655bbf0c16b9da8e0581679dc35b48136e58b680e027f0b436d70ea7815bdaedafc8b661d39fa9c9aa906a7e056f6bb6bf22bb38fdcc3bc93a1e1da181527338629d2a1906c1018ce8f81b15fdda4acdf9a05a0e95d2feddbb2c99fcc1babe81112c76638125d61de98028b3080bd743c9b94fbea181a4414ec7360938f3d02d657a2e41b9c741109e6a335137c906ea6bd1df069996336428daea6aa019a581590dadcd5b594cb2c1bf59015fe8420342a4d716f9badefe4e51668d99362563535ca3ae820709e5f502526b350a416d93e47e77206a1482db27c8fcee40b02b2a2f1c17b4162e47c1be8669bd680469c8f3c4ed9605011927f01323ad37b02c6b6b7a53d16d3f46982aea6700945f08a48cab5a759e052184d4c9a5aad709c1bae252eb6170c82581184168bdd6ac07bc50c0aac29f80854f695978c3eb9aeee4f24290b9ff70fc19763ad7be5ba2d65fb00a60a86f7b20601538e8b1d7966bafae57ab6b6ff7933ca6c34fab49ccef261ebeedb9caba69636696b603dd889d3ecf68812d3a7cdd3464b0de9068b7819cc457a1d769b92c87c6a4f497049257996ea7fe5fdb5878ff820597136833daa30b1fb71befd4184bbca8e058a84dff6dc70de12f470277873be7e31fa6a05c776a1433eb98542e34b95439738523135eef0b0649b5733f970688d9155303db4f2dc97f57996f62ce109197d54941549551e4bf50783fefad785a94cd69c15a4c3771f96d0c0b3911fa7d64da7463f2709a794e1eb034cf0233e744a0fb7277c818a03f77383ea8c60b9af40aea441eddf1cd40bf7c860af5f4a53d63cdc208ca2240a977b30333886eb8bc381cfaa00ba5c36a7e174c3ab2444f252f74d3116b997587cd3de0da57d5b4dc99b0aebf03c406ea234699a05d3a61ebd368b309562ad9b0c2ba469e814a4b8fa39d7a6516ec37d759c0b47c3af7ea5952abcef1155408e4269e8bf29e65d406e590424b21b78b040b06e4025bcbdc4845a49edaf77fcd45443b344fdd69a69679e288ebaf3acd8c9065ea81359162290b99b9b8ee5356f8afda895c13fda581d3f2d7c62372f594fc0a785a149f996d9984939ba6b79d13763f2cb779e2712166b1afca7a4823c0817631982aa046bf624c75659f36f2c003d63d6ec581efb8bec94221fddff49c03da55be3f86e4e851d71c78e07813368a70ca35a4393f80ef198d7f7e04f43d347b5ec8ed21f60e71b76d1d5df2f33a71b4e5ffeaf62fcf54a41d0f3e73a9fc5dd6401e8fec6c8b6dc1a7d556b9205a099bd814102999bc9d1056d7c3521758abcdbde99ecae019fb66fdea58eb62029ecda7b569966aaa01d95f8a8ecd10136f5fb4db4bade1abd21c3c9a05994fc33da533ca59f1403f4ed50ea82d1660501f8869fa6a715d9c7278e0ea7f2b2dd6c8f312d0a6ed429f16d7374f1340c543994efae5d869322cc94d3c1805a43d52c0dc34d49c5112de2668604fb2ac32e76d983dd241359d775b9e9415b7d0556cdc51d56af9cd5fc7bff0089be71510349320de27e3e5a71fd007cdd430f36eee1b775538c2fe167f6d19d10b2c53ac14037a3fe64037614702e9687f333ea976b8f23072e156bf3eff3d4d02768f4bbbd6c6aa7204ed1e9777ad8d54e40a9141dac8796ce0b906a6dabcf395e5e8ce04e72958ef203988d901a2016a9a06a1657d50b21cc36e0f18965fa753838e22819e4672c94ec294b902aae0b9506b52ee497a3811cddc30e21ed4ad3d03054e7592766253dd8182a73ac93b3129eec0a3373344b159a98803dae8e142b9e9d29b9a89be8efa59334a5578fa96095cbf7a981051be6500f842cb78007a800237fff67fff4800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3813444648) (instOfNatNat (nat_lit 3813444648))) (@OfNat.ofNat Nat (nat_lit 3813458236) (instOfNatNat (nat_lit 3813458236))) (@OfNat.ofNat Nat (nat_lit 156079163261173187387648933193705334305709161818028511969481398418019808076988358999388002363865682747511526313562700251221642216327662666369095414287647077661379112542412022351729010056091441767474468938516118305800473564099786430003087484318256539906932277764411952004826049600981282252536178324871734221839975274431180534789386848885539043596088636142402099097343669564119616328906308657084355940583873079721366581355897524999973493775737193059225155434138279497436483615135461227318466831924533473630031395753760243164589781569330403161402357850046114337953416934866046868779344875780439701306992946547254737133104281405959599976451885198309025311954576462750458338781227995948215025740287209471122084077280168069067127935165351728051320357825416532052891685780979189042614568058111880520720177368552268938657335169391815854400668519061172845239098184873124452808566416448300165418839509582322190318516285667556078076526297373013294165363230985976803486162346208612885481244375122268790018177085435692224757472261967188287604962232609149663028297735404706672134054114787273183220970911167018759117538980540937388459161950337075164345012057249027660249908369386811156804073210651109002844351597879533802129227589201566810294572249124456918823529855737462546628083951136324112450898539036734935958283794215273632175362924361774427282495158261232119209512070943428881437299392523058900374537093179496023647397126367838582940766943223258071002806284145132538257649065928598153105248210544907979732041525839269930081068184316939187066475236674224038153411196844017333252469440108939360234907637939235083147216276667692893259995032018381633918485320572953015228794516510382034633632784910356749181310326495379899128759491494643286089466777362717615592925877065718940611865909736703205895160670234557729302838813048492787459933306717126116645501991673852093930041554295296487815618393611101152862467217846326687501633443636867675682135657156198084567889980595671697894810277494332730607927747022635643262845589207553089915426473689587647117424792002276362951083815721786440258696027564868703375405925286050637464397946473429397017619493754833396348327217136906222582258309460679999329916471322202921103920438284233535322784630701986382587412590005773934924323510670077122708651892942417776790141514299406683227451352806333981446657814676511371068444476871733762252267416742898619475415676381564692799354053900755209821976015824130120024296801008309008616876226678936963534293210025640552383719971828733756677032844069103380344860387316317153717926616501836986099248283768141788165953918894992708800093078114441028532446580105273903508939213403276049151224965768727587698234290075517212007669948826812425946287186674527595286254291491101698783199968232178981179003328987605496056369228818901795030926620232365124423563804099400467456359483698245958530043529521075652594774496598129073917476506454963499613100255760203658341287336908889159211988501609408962237048464779114531630869920300696794745103450399263175135599075820802027003153277842900029328800533925762624128125629460527029918460320564155615267991495516378387363033453261546956512470914630776295057623833650641479020303390270350026988097890607507517085624616408668350878061256895753645780757242501584942090704173885536871905098322635001053975175202612644963157072472279257146203125706316752326823006623427801901567407003387235545733969986738260858044528128007881448122556072819017234174807947694471704619083256113520917360747570237327156257444107225879729974448688733648783936657899401472401874364545448470886606163079331969252081960240283859237322011199836992530440944132300456471803734876572864744573464543167976350859523138421685433004143475174045804233014357206573266008756686919256554582601165015556027609919855059951598417465379426348587536530064699579743179167896696168962863104498528724688204760882940192916026994560825555841133674596748548599085688450856679592942456756635468102474339732969255590012722059941130294209457072202399218872546053111786784372910873178070685665310911518745814985957462768265755553755072175510846658319153126695121454999730346949949586469796592841678931038155351029075860559207628982472444228797057369166016323390737630984371035550016152170810295890082885903677558901265910905002346809999908197270663266610457263847980383953027305039476263756827449342637380841164728270181465263751810036328652724791858045123961266848453581609039489902688112819689209433107033427032482259775375183758262730262548488224669619942649076776373388861451876333315409795138420807342689227610020156189539581169707281851359848865173658696884854425973264608207152331771189062799045086785515352427654298071244335657925607001236824919768996610833366187400584865214641792758095651654498420582653262497758060755906622998238397379131185821004386477344701849187918845886596047438822549495312617869244684722213830336973468763049290618331087864374242344307970831206270448627917307575971135233816152154006763058390634393043967161601461545534838514633737226233955194378954134727041987434248609916023780374327857557229266368963939649252179726708766226085681897625096284181783191981916160) (instOfNatNat (nat_lit 156079163261173187387648933193705334305709161818028511969481398418019808076988358999388002363865682747511526313562700251221642216327662666369095414287647077661379112542412022351729010056091441767474468938516118305800473564099786430003087484318256539906932277764411952004826049600981282252536178324871734221839975274431180534789386848885539043596088636142402099097343669564119616328906308657084355940583873079721366581355897524999973493775737193059225155434138279497436483615135461227318466831924533473630031395753760243164589781569330403161402357850046114337953416934866046868779344875780439701306992946547254737133104281405959599976451885198309025311954576462750458338781227995948215025740287209471122084077280168069067127935165351728051320357825416532052891685780979189042614568058111880520720177368552268938657335169391815854400668519061172845239098184873124452808566416448300165418839509582322190318516285667556078076526297373013294165363230985976803486162346208612885481244375122268790018177085435692224757472261967188287604962232609149663028297735404706672134054114787273183220970911167018759117538980540937388459161950337075164345012057249027660249908369386811156804073210651109002844351597879533802129227589201566810294572249124456918823529855737462546628083951136324112450898539036734935958283794215273632175362924361774427282495158261232119209512070943428881437299392523058900374537093179496023647397126367838582940766943223258071002806284145132538257649065928598153105248210544907979732041525839269930081068184316939187066475236674224038153411196844017333252469440108939360234907637939235083147216276667692893259995032018381633918485320572953015228794516510382034633632784910356749181310326495379899128759491494643286089466777362717615592925877065718940611865909736703205895160670234557729302838813048492787459933306717126116645501991673852093930041554295296487815618393611101152862467217846326687501633443636867675682135657156198084567889980595671697894810277494332730607927747022635643262845589207553089915426473689587647117424792002276362951083815721786440258696027564868703375405925286050637464397946473429397017619493754833396348327217136906222582258309460679999329916471322202921103920438284233535322784630701986382587412590005773934924323510670077122708651892942417776790141514299406683227451352806333981446657814676511371068444476871733762252267416742898619475415676381564692799354053900755209821976015824130120024296801008309008616876226678936963534293210025640552383719971828733756677032844069103380344860387316317153717926616501836986099248283768141788165953918894992708800093078114441028532446580105273903508939213403276049151224965768727587698234290075517212007669948826812425946287186674527595286254291491101698783199968232178981179003328987605496056369228818901795030926620232365124423563804099400467456359483698245958530043529521075652594774496598129073917476506454963499613100255760203658341287336908889159211988501609408962237048464779114531630869920300696794745103450399263175135599075820802027003153277842900029328800533925762624128125629460527029918460320564155615267991495516378387363033453261546956512470914630776295057623833650641479020303390270350026988097890607507517085624616408668350878061256895753645780757242501584942090704173885536871905098322635001053975175202612644963157072472279257146203125706316752326823006623427801901567407003387235545733969986738260858044528128007881448122556072819017234174807947694471704619083256113520917360747570237327156257444107225879729974448688733648783936657899401472401874364545448470886606163079331969252081960240283859237322011199836992530440944132300456471803734876572864744573464543167976350859523138421685433004143475174045804233014357206573266008756686919256554582601165015556027609919855059951598417465379426348587536530064699579743179167896696168962863104498528724688204760882940192916026994560825555841133674596748548599085688450856679592942456756635468102474339732969255590012722059941130294209457072202399218872546053111786784372910873178070685665310911518745814985957462768265755553755072175510846658319153126695121454999730346949949586469796592841678931038155351029075860559207628982472444228797057369166016323390737630984371035550016152170810295890082885903677558901265910905002346809999908197270663266610457263847980383953027305039476263756827449342637380841164728270181465263751810036328652724791858045123961266848453581609039489902688112819689209433107033427032482259775375183758262730262548488224669619942649076776373388861451876333315409795138420807342689227610020156189539581169707281851359848865173658696884854425973264608207152331771189062799045086785515352427654298071244335657925607001236824919768996610833366187400584865214641792758095651654498420582653262497758060755906622998238397379131185821004386477344701849187918845886596047438822549495312617869244684722213830336973468763049290618331087864374242344307970831206270448627917307575971135233816152154006763058390634393043967161601461545534838514633737226233955194378954134727041987434248609916023780374327857557229266368963939649252179726708766226085681897625096284181783191981916160)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece149_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece149_q852_oai
