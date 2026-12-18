-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece848_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:54:34.632965+00:00
-- url     : https://prove2.me/submissions/d2441281-9ccc-489d-8b21-4f1ba8f83794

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
private theorem piece848_q852_oai : Chunk 67865400000 68003100000 :=
  certify 0xc000a3ffff661e1f037c04e424e28cb00d38b6da216f121dd80acbb658e88ef35a0c10200051ffff600051ffff600051ffff200051ffff3d7f42856c54dc26c2d92017f084d124fd149217140800157fffb800157fffbb9035405f50cd12a48604000b3fffd4000bbfffd3ffff3fffa40007400019991575dd31db9dfb14b340206005934d0ca4c9586008a6dcb9cc10eaab374cb006c2e59b7b2a9cd78439204000940001ec849d276085210ab1f2405b140ed69e37c404e58e04000a400019eb50e6613b07bf36f14030c6a15614e6c830928e0182726e6753a79f98732402a45cf86513679afcfb960187f1152190794f07ac7033821323b98494cea58a01fa62fa8bf9ba68df0403905d0d78351d998b86022e897e44a256f9fb71408001580002d718e304cc07efcea44960666c2f205b01d8c0bf032744b80e82a7bc4b6e3810002d0000469a53312d97cb275cabcd007238ba3c6d17be96399206f2b3149422f0560eb8cb00b7db001ddbaec4e7a074bef605dc11a0e17e12402428a17d02b9106854e4818e895625f36944e1f94900c01f8101c9fa29242e38064005cccc9943af3431c02d8622949e0b6c73e081cc9518291aea082ec03168c7c66f55a90de810002f0000574814aad6321ce985c5006e80e2a54ea4c1419e381cf335cd012b426aafc0c4c798d67078b0a9a4796073a798dc71f610d8df140f4482be7dc078c997e04000bc0000df6bc515c55528b50dc70063ec0eb7a6d4143e11920015235f4d2bae770d234b031d1cbad993f60b4ebe38048445ce3525f877272c90378a3349a8ac6354608a07edf926ab2a2b2f52d140313d56029203d01fe08053d8ebed555892b2045032e342295a2aa277c61810002f000038720d96601f96b242f1c018276718ad953ab48a28065cae300ca2b6e7cfc5020005e000071cab7998b4153c42f8a06b8647fbc50473d775f240407939ba7386c154362804c261ed26d60b916ec5019bd50bd6b0bf2c07a63807a1cfa42b2cdffb5dac903fc185cfd8cef0340b8a017452a69babd9a04f408001780000c41fc4a3afed150a6e280586b8b7e03e27c810c50014b7025947a344e98204000bc00001e60dd9482b1ed56528cb03678d246ab7924a4a10a58103c7f58f73b6bc3c771c0ce8839baabfc256e0275af93178b5b432531405e191062fb1f432d386077e7eb6ca0b4ca09f43020005a00001fc559101dff88363e79201b6ccb64a4105b64aa3cb036d4ac031d15bf647986581863f09402a98648f3c12c0c1a6f75fb13c322120818156dafaa6bb9e64771c0800167ffff8000d7ffff80004800018001380011 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 67865400000) (instOfNatNat (nat_lit 67865400000))) (@OfNat.ofNat Nat (nat_lit 68003100000) (instOfNatNat (nat_lit 68003100000))) (@OfNat.ofNat Nat (nat_lit 227297021379267295697509923348577877859258308157437252091374484724381618631100566522433403349708544657227468590198620574821171706639867573441903864591622621508747107296450120546345349739195061297470020769051137691070731558640926914143355844521675685559863064918901194896238017582329885705363411933184362226326487762723385262193388471601601628466703004864114046498571869976382541503768458198297948860621107846085157428248584456653564952683959568576204411719162249772408189769448257748010814577262958804691947271332813501410436096112376343068956326491751990409402541671282572578661135967489710036166923958907396633813581256518629264705717045384924199125087834567126581276297458405536039270132700184507497096231468790340635023747710307112657233066630898796146592313938931164144373173212027505379606092772779094550754558125099502551688433167483525481167257780493526856673492034218590863305866902206425593759112245167425266060185518439289786288303250759891107818697055037090445257929418411006049563117317130029313968911844332872907332249120076204353045532381763187379896799068691349507101445208775023103613364043607234714115352726758929026027180322728514084213134592245002923833337288489511603607376150823792509976424316672359882616865403536248597306898618038988709693286057332243832840363762562519935661621584006758620861999185468500575358647479757416243924111881315402331683538344364003105563087998292802857116855908153140131481584577225570481931585654960625518133013507384890300287318105871669865937764137548754581952395746555339026327333156754820038683738080086274753826839739259164009515560045438919478863438364833315584517912563667558323303807630106847435951749243085376568581051659399735171225381565660347973813133690344369659174551467489893764431700635822117330712747745135973475515144151766192664823665727433161876285405197796034172451803546438933197514220012348421927559482262206476636262046656731631477449229599113811654256369185737117858779739516611050804458325408730983053144801308086993269292281491638240935310328884577496616090336142513791736393010523869820202014094609458086567175416019332974477393946144449301051218667582711395120830123855964425533297572976226459462689270480596822418259044235193372413142471015971055271981461552771173792085794618922199215283904662871068760333431751061274641) (instOfNatNat (nat_lit 227297021379267295697509923348577877859258308157437252091374484724381618631100566522433403349708544657227468590198620574821171706639867573441903864591622621508747107296450120546345349739195061297470020769051137691070731558640926914143355844521675685559863064918901194896238017582329885705363411933184362226326487762723385262193388471601601628466703004864114046498571869976382541503768458198297948860621107846085157428248584456653564952683959568576204411719162249772408189769448257748010814577262958804691947271332813501410436096112376343068956326491751990409402541671282572578661135967489710036166923958907396633813581256518629264705717045384924199125087834567126581276297458405536039270132700184507497096231468790340635023747710307112657233066630898796146592313938931164144373173212027505379606092772779094550754558125099502551688433167483525481167257780493526856673492034218590863305866902206425593759112245167425266060185518439289786288303250759891107818697055037090445257929418411006049563117317130029313968911844332872907332249120076204353045532381763187379896799068691349507101445208775023103613364043607234714115352726758929026027180322728514084213134592245002923833337288489511603607376150823792509976424316672359882616865403536248597306898618038988709693286057332243832840363762562519935661621584006758620861999185468500575358647479757416243924111881315402331683538344364003105563087998292802857116855908153140131481584577225570481931585654960625518133013507384890300287318105871669865937764137548754581952395746555339026327333156754820038683738080086274753826839739259164009515560045438919478863438364833315584517912563667558323303807630106847435951749243085376568581051659399735171225381565660347973813133690344369659174551467489893764431700635822117330712747745135973475515144151766192664823665727433161876285405197796034172451803546438933197514220012348421927559482262206476636262046656731631477449229599113811654256369185737117858779739516611050804458325408730983053144801308086993269292281491638240935310328884577496616090336142513791736393010523869820202014094609458086567175416019332974477393946144449301051218667582711395120830123855964425533297572976226459462689270480596822418259044235193372413142471015971055271981461552771173792085794618922199215283904662871068760333431751061274641)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece848_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece848_q852_oai
