-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece569_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:45:03.819834+00:00
-- url     : https://prove2.me/submissions/34c4d1c5-3f88-431f-8fb5-c562d6c7d11b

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
private theorem piece569_q852_oai : Chunk 26930879140 26964300000 :=
  certify 0x30004f0004d0004b0004900049000470004500043000410003e3d3650165644f5b55232c08d9229726cca21055da480977936467d00169d6bd2c039507058e2df78a9abf960423a25e78f26a807ec4cb002d2dc703b3c3143bbba581000650003b0007300039a2260e73c13302db8532c0407a6c425e7300c73a696010613bf97e0988c879acb00a32bcdc39a5007e895a5815a67451bd4428d5e61b2c0060a2be438f03127868e02cc133242f05cfe6bfd2403982409176ae71ee95e4816f775090e0f96f5f14500c3e193776a85a58dd7920788ce77f390b2f1cf40621b0f62f4e6fd3afd64810007d000340bdf7b1df9dd4257b4f2c04f9419ef8ecf53754899604d979f1645e5dbc903c700499c2e1462beb800c63807e280c37e8abcc74c100a6b65185c57e6aa0e8a022c61728d93f510aab14080041800182e998a8f7aa51d662a8e0283020010e0005c750a689ea8e517abb99201db2fc334794f78090f240448903f0fb2045be488e00d21fb0864c8d86a9040264d53789cbf2bf1ce281d71e9fab0ea8eb60b0c045ad1c38edc24e393860400224000aedb87e63ae4873349852405404de31d8c4f591648e0716f05cc7a38caa94147005be86071c88d63741a38084aa6dabdb123c90d31c0942c7695767a254a2228079ec369a403eec2994502fa66c263b306d0baa1802d88b473f70e803941015b0e6585aae4c8efa18054e9bd7c3aae155430c0e78a10ce8485c09ce0810008900026d9d4a57f50dc5d8cbb1c0e5563f183863ec8f7e040022c00089ec7007c1292bd676d5cb033dcbb147eb029050729207a11bbf26279cfd9d71403cfcbb472dd2546d9aa4815559c8065b2cf0147f1c0c627315e44c71869e8079a35c03197a80fcfc0d679b85754e605c538600e5882da96aaad313f007352abaf476a0b1761805b45ee236d653d3941036c06f25260b796028203a7355785b420d53df94b0141805e3a1b79fd9d39c97a52c0678e3831809dd0cd7e00cc2e9fbbc8ed52cf4006bd45511f9fa648ed6480790508f616fac920fc0eb49dc2aba0bf4cacea48008ecb1e73cbdbcdc080044800103e2e0cf411124a71538e02f4df08324b5ace5acc70063577f6f49d09da27d9201e1522c9f665770914c70319fdb6900028fa8cd8a00c3deaf636616dbb643000bdd1ce50424a329f80ef04cb76981f464182c90320aab221d0730537a06f43bb1661d5ab2bb020011200039efb12ffffff23e1ca692025d87734f8b5a7a9271408004380021800198000880005800038000880006 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 26930879140) (instOfNatNat (nat_lit 26930879140))) (@OfNat.ofNat Nat (nat_lit 26964300000) (instOfNatNat (nat_lit 26964300000))) (@OfNat.ofNat Nat (nat_lit 7851996403748568025868842559950887791252341652887706369081324962789624479986896932349947125120760676471401540277928963163988453767133126490495967663701425796547804024426011507260858827125437499192472846224403536912429307505735567325774736386540670273812719317291672168366243682731383279232674090037611903600722677669436568050336996372164710189758659794612843039288813791895208960221105632623741423178106733856784915408909272281130833174243348728133917918175951058053370494842236286497199232802290654729932993630207000494548074033678186556255656176480066741990574115842151202660296102881583683975891287064360381084258024917367712244582694829765692856257480228242053569661533925001494347958355222834015811664734380945794190227615273912279509213018201214622898172358248597685371556178211671031826952248424655085804976967756188486796700208473165591780676130807863662136933401681356350175266972298575731430702703342274026293442574086209360176528695471323993606800866303658971807697865956402477427255558893968986396284896683998085342183069245202281804138385814020441147195960698154129245145997722099932983216608121422353658801976597531342640479293734274772668029740502442659611352356727417713460441802461860928875736760140526405978050901704070066543959645907048599654828626145637932263641988580520798481597206797917628692877320282125325684941816061553570291013028175864079416983445761865248578081445371585780283886064936743556052010200085252459325031344996848525826029820616597884110722756877264017699910197203136508613205199340203071187305602482908341386495490639909738775486464165670293742941323371379934962156968429519508197394142533895929883541534317725566228371275760040929200459851802075754606611121146199274322836148443762907704806454331567592135097107967474421320549994569931475868480646273198144172112384874077976830300672825247162538898136762465559561477904656860297831265069610164597964879805694957140966931075477423079765246072976093436814428562649420400923426426366290046832237199188823496362021812768095880572492014851130564965632658775508267449552597908849693330715321433565091708296302646717643618584299588646619400469522571692251394883804603111601358961046194042384185928735048234595391274552813703768456966389104646) (instOfNatNat (nat_lit 7851996403748568025868842559950887791252341652887706369081324962789624479986896932349947125120760676471401540277928963163988453767133126490495967663701425796547804024426011507260858827125437499192472846224403536912429307505735567325774736386540670273812719317291672168366243682731383279232674090037611903600722677669436568050336996372164710189758659794612843039288813791895208960221105632623741423178106733856784915408909272281130833174243348728133917918175951058053370494842236286497199232802290654729932993630207000494548074033678186556255656176480066741990574115842151202660296102881583683975891287064360381084258024917367712244582694829765692856257480228242053569661533925001494347958355222834015811664734380945794190227615273912279509213018201214622898172358248597685371556178211671031826952248424655085804976967756188486796700208473165591780676130807863662136933401681356350175266972298575731430702703342274026293442574086209360176528695471323993606800866303658971807697865956402477427255558893968986396284896683998085342183069245202281804138385814020441147195960698154129245145997722099932983216608121422353658801976597531342640479293734274772668029740502442659611352356727417713460441802461860928875736760140526405978050901704070066543959645907048599654828626145637932263641988580520798481597206797917628692877320282125325684941816061553570291013028175864079416983445761865248578081445371585780283886064936743556052010200085252459325031344996848525826029820616597884110722756877264017699910197203136508613205199340203071187305602482908341386495490639909738775486464165670293742941323371379934962156968429519508197394142533895929883541534317725566228371275760040929200459851802075754606611121146199274322836148443762907704806454331567592135097107967474421320549994569931475868480646273198144172112384874077976830300672825247162538898136762465559561477904656860297831265069610164597964879805694957140966931075477423079765246072976093436814428562649420400923426426366290046832237199188823496362021812768095880572492014851130564965632658775508267449552597908849693330715321433565091708296302646717643618584299588646619400469522571692251394883804603111601358961046194042384185928735048234595391274552813703768456966389104646)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece569_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece569_q852_oai
