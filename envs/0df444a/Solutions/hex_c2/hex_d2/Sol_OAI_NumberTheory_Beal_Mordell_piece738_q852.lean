-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece738_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:50:44.392761+00:00
-- url     : https://prove2.me/submissions/3b490150-6d8a-4bd0-a3c5-c29603cb7d42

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
private theorem piece738_q852_oai : Chunk 46294370308 46381606349 :=
  certify 0x5fffcdfffbf43464c64c2609e40af6581dc4dc349c1b5e4da32c901ece1ae1e7b7b850d18a06032eba9e31448f60c3037d52ac0d62b989ddf81f56d547641e51e14b0c0cf7e60ec8318d9c01e280ea05bc4a344a50b903ee7959e5cb465a5d8100026fffd900026fffd500024fffd100024fffcd9d4e9bf710e45c0deff2c029b704c0788e763b66a4803510ea3c902dcdaabf1c0d0600486c8be2169d9f19ac703a706a3be74fb953443920400093fff4c00093fff91d8f4d6fb6258f72e89240f528a9c2944ab66772396031e667bd19abb675c5140340ead5d8ea9cc6f16281a0c0b729324ec97c90d5c58e040009bfffb40009bfffcbffff3fffa40013c001340012c001240011c001140010c001008b47df1c94392de09293403eac3145cde993adbb2960651453904d1343927bd240c3dd32fe1a419107478e00caebbd13eb315d0e914000829be1b52c6cda9b8e00061aecf9e35ab2ce0c703309f2abe7e8775852f92040016c000f400184000e1be2ff923e00af2502bcb0161779b2a6ba92a4b7e381d65c9865958b9becc100f4fe711690ea98cad8a072794be7a47e221544300fff470034d0dc7ff8206df2d452334c44643914029d4b3cc6321bda4a8601ef23f5a28c8d793904700a25ffd196a65239c1d92061e4fe5c1c81d3dd2b14008deabe0e3f474191628100065000350006500030b2b0da87e45d1aef8c500b5bb761734a3df19fce5811f1ccf513589e7cbd51c03be7e1beee411db5e80da633b3be69d4228fc02cd06d16ba137aefb8a481a92baa63d427c8fa44502196e565469b42f118a38004889e007223b319631c0e26bf0d0e3e2b0f052280d36a62ef6180dc96fc04a0f2bbc2856a25c80521758454872749f2c501d400afdb63607c0782011a76395500054b0904034d79c58d96ea9dc8105769b51fb0f534f4100a0f78b1ae7de0987a0400194000b400194000a7925d12fc4021b185fd24023780ba857d2f211fd8e01332e3e2523a9d567364b001400ecbc6ea7739b6a380ef637e6138d837cedc4900745cca5ac77d6ede8205c098313faa6f2b3f040526d3bd79bcc7b1c7e07db3384564bb02ee704018ee75d3b790a632e08161ef6a2bcf244268c100803b5a44202d0565f8063e83629b5135a1690c00ed41feea257c025e8075ba26011c660bfc3fd2c0dd23f9aabeffd2c9e80240898d5fb792d893d72c08003180012800188000c8000a800078000d8000b (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 46294370308) (instOfNatNat (nat_lit 46294370308))) (@OfNat.ofNat Nat (nat_lit 46381606349) (instOfNatNat (nat_lit 46381606349))) (@OfNat.ofNat Nat (nat_lit 1973499386967225974437370836533829754648883076667941423423459700813918594320705816077094642751439196580292371622218471193887572818422986435540692046183060865271882695864182475491167512427358563439454455523720335790065581363928258738351079247444753578888237626261024177991248201347862054876694727696396028193660985157820033831145668358456204032771166841130853054460281974355099456317438257483645534934465103045177927089270197280103733667120821927524070980596583765286050477853453935069687338775853519929568056369455957949478751331414079658630256584068587854592457435800198322534220810659091415033561729296366225115145597430394854022107768106065773883391612646859321703375818576725032010379776126677110389992884166461995071126099888085321028035371316510141295346227520536979464718783659248500222611314080297155623067602972911280734783352710455248253032814446949092000842292349585132266734012266682587948362080768758578692781642525972750391485375108010280503980001250219223832660602158633791395218499216826664811268728563954162166877809511138120371008659762723356777267793298446283960369399898786512905150841599897074661533934933400596004638892727213980926741151907458830530933310385277940938074268800849614109110020851913088539231187497357588796851155795402235997820948045022174496082272006978480282862681177948720257506322497263579519999527581795624833426184217735026650140268697693327421380381093953913207853897029228257101386562563648791697879963849734555687066424898434345275913852606412082579649697352511543694408755165244935014881297377292346208371182121444894572548719453027271433972461677200592707415312335176825742442331510515570717134409621732814734081175357527384384615425411367563664086389398543045061455960621377454025966947602242167060875372053292799382090030923827241657243909769701294652319093299136557314286779045277972305561159398196963694050813985755281545910484268287670570771973048110243843335521971234119990034041605943421672436609815798269327064929110107532084886235128799381763563484909016015107065061545484591818362191775639454068098663726883810249345199636718799800034779631950756192052297656669178787786423795187723) (instOfNatNat (nat_lit 1973499386967225974437370836533829754648883076667941423423459700813918594320705816077094642751439196580292371622218471193887572818422986435540692046183060865271882695864182475491167512427358563439454455523720335790065581363928258738351079247444753578888237626261024177991248201347862054876694727696396028193660985157820033831145668358456204032771166841130853054460281974355099456317438257483645534934465103045177927089270197280103733667120821927524070980596583765286050477853453935069687338775853519929568056369455957949478751331414079658630256584068587854592457435800198322534220810659091415033561729296366225115145597430394854022107768106065773883391612646859321703375818576725032010379776126677110389992884166461995071126099888085321028035371316510141295346227520536979464718783659248500222611314080297155623067602972911280734783352710455248253032814446949092000842292349585132266734012266682587948362080768758578692781642525972750391485375108010280503980001250219223832660602158633791395218499216826664811268728563954162166877809511138120371008659762723356777267793298446283960369399898786512905150841599897074661533934933400596004638892727213980926741151907458830530933310385277940938074268800849614109110020851913088539231187497357588796851155795402235997820948045022174496082272006978480282862681177948720257506322497263579519999527581795624833426184217735026650140268697693327421380381093953913207853897029228257101386562563648791697879963849734555687066424898434345275913852606412082579649697352511543694408755165244935014881297377292346208371182121444894572548719453027271433972461677200592707415312335176825742442331510515570717134409621732814734081175357527384384615425411367563664086389398543045061455960621377454025966947602242167060875372053292799382090030923827241657243909769701294652319093299136557314286779045277972305561159398196963694050813985755281545910484268287670570771973048110243843335521971234119990034041605943421672436609815798269327064929110107532084886235128799381763563484909016015107065061545484591818362191775639454068098663726883810249345199636718799800034779631950756192052297656669178787786423795187723)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece738_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece738_q852_oai
