-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece386_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:38:45.562436+00:00
-- url     : https://prove2.me/submissions/4f71a457-471b-4cb8-9c9c-344d943f48fc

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
private theorem piece386_q852_oai : Chunk 15075159348 15077655204 :=
  certify 0xcef8a681e04297109040422d05b5984d9af9d28e0176694bfb60a9b07d2d240c3ab538a35109778d2281059153fddced6d5e30c032840c864e22e7a798602681cbd50e3427edcec702651d4165e9b1c83498a076fb641ab38e53e98d1407068f617b8c24c2cc88e029f5f863606d6b9a90403a9fb390a8ba34004a28141825cffe0b64017c1021354250b996a43c96181333d4446d36ca6dbd014bda372fa1118209e1817016eeee9d20ed0ec04cc75691e1cba2daa0800756b65ec87aa3cec01c302ee72c2e5d39de09601a022818ba9f18d03f00600a2536488204359379a0216a075b64b7e29bb02001b48f7407528a5f815fe339da5c638a91a492c03b5d4f93f8068eaee8604af33fdfa5fc2ad40f9393f8706b8e8817e04d560d3fbe95de12f4032046b2416e071443e8e072bb41ad9770ed4e408f0457fe3a937c6e0402690a92dcce33effc700f0bf1a9fef2085654f92013d375961b376783b01e7246108e5e9d57368a067600bfe00ae9537038215f7251552cf6861809b4950f49e8a36dc06342731d08951b6e005dcf66e111bc41945140547f31c379f6f80488606e2b075ef166982e402e19e26ec716c134608046cd83c69a1110fe3dfb52d90179e449f90ce426dd7e4daa840f5242f7972450061c43f5e3e43d2b985e452b80555aff2822d1a08ebf32770b0c3b20b7a33a33aaa818412c3f1c50accbf6ed641c9b49be2c3b62810009afffff000bcfffffe4b8dba42fc6dad7751c00d9f5519c7f2bec47e0460d2209b36820548ff4b033960568fa7039cd4439206a47c89c5e7ed522ac4702817ce9c5bc118ef055a58072cb40c1ce3af03130c04c89dd47dd86649a95e481bb9bda537143d9ac9d4900505449f0b8ea164e78a027b66acb0b17725a6584b007edc4b93fff64976e181509b5702dc39e0f40a4901ddef1328f8c89fb572920532e512a7e8b4520b232409af41b73d87a82bf788e0010f361072ec209b1c300b775a8e1a6b7a9532180206230c1dc7246261c50337d02fb15b128529e1800f4a0d935294ff2e04502e0572777e8442c45a181baf8f3dafe369e724c50085bb2669e99cd39d78a002bb982452f6e0df0d140d6d9b0eb932fb029e081861803eebb9d552750c06798f6d6ea53142718607894ed6e8a2cad563f021897b539c5213a5428a06a5eddf77a69131bb03534ce4f6feb5781972fdb3b8dd61474c100287d2daaac325547a02350df2f043de5dbb01c5cc26ef37fbb71982045cf5b63f90829a43f0262421f0ed81cd9d9f80ac989e9c573e15b7417cd01a7464d5f36f8e1dd82070938633aac58b08f400bb5f10503553a1e7e0192731d4febbcdaa993240c99f3e43241c19207e0234cecbf85e4edeef403bee9957e4177da86ea9606dbe52294d2f62e6f4035f98e9cb3c66fb7600d02e61779156350594702055fca738a4daa72027871fff80f1c002f401142c81104b683c87e01e68abb72063d65bb02917ac175a476a9b80324837ae2be08cc087ec6564d71f1eff6080f0f21b598107acb900a0ebccddc26873084e6fe2b2016876b154b3795ce3f8005f800118000a80006800017ffff8000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15075159348) (instOfNatNat (nat_lit 15075159348))) (@OfNat.ofNat Nat (nat_lit 15077655204) (instOfNatNat (nat_lit 15077655204))) (@OfNat.ofNat Nat (nat_lit 33569934519289963139767589003185717611533450148905328339018685021409819505287613297852641512854421067528360886907757983589683360602898898606601462864850066409584171282747971060608410890388742150004275928638809229012877079035739548154127594519464503839924547922273434078535834853343636161491094687838797116218287280940543715498976313554875676667342474380955125236019534158215614666099114932966820970144881301354799691964254934096988931910682580023898861225797641062961561527374533005042621881218406678207160145071750074998642023767532582508679962809260092032939243488201065424048336250641508986964549345704863248251589095033186339847745091672245640913353777322928547394815609889068996948120410939847116690106919102144542408449845150371328913652724179610948557392341198432696098153202849293459642250270876839743637724153770945515546703286692533706697635693317446450981369337470261043563971136050622258615662696719180548114583135316895021443637702421477933079215612772823658651165603581611340574497065471167198063415314005924886298372800803198717188230008990560960339840257608942969767427121922664392402381036964637104419461283631272583100549065701268603902338900753111273843856057374535697248624786476101861568223918840367264263019960434344412360244576638840939937468786429740525613181430864384884863494652981851001078860233232810148787870301416825300670316071033136727260768018427899644952121089960642692612070911898741964158403463015297833362463428450799165717311209712589632493083112707791151382142732356236761245553611017098581526293333084300376966853755176399339258614911957832156431326514363604037161990356225943617787972182741595231464259266872505717426099003197998688691880705909928033335798248107240320413118877201573002693202114673291787727100096676519417119579172851950820643588948434022485042176063992890942773338864602680700144877929853485385101166269745508887513131104102692642363148087867482420693291544840411553812825880668763210379404100081294442588076351093379096931600237390260310211077306451280343169459531875577425400015232616065347638781299265375752667441138493538371249261219606429278079405106304122983963583007847934947376455732856105906903593668738512879656828424773960649700046473049875334827816496699775124888105695011532951463336704906343925627266408233711188669619376796138126862555909355601529244911320087831557574002550399033911229213548540089673129322581228198501130253550712525321671453177632622454595087832384051412731249931921410342046094688889317953851809394845246028143167257866973140236844396986265922414100966789821533966013936675825401505333079760250429547385353446831017971469422877086009609240605389451247245241631668866840365431355549979816321768421070966081317987516847655869699396060984264625864486295159963651) (instOfNatNat (nat_lit 33569934519289963139767589003185717611533450148905328339018685021409819505287613297852641512854421067528360886907757983589683360602898898606601462864850066409584171282747971060608410890388742150004275928638809229012877079035739548154127594519464503839924547922273434078535834853343636161491094687838797116218287280940543715498976313554875676667342474380955125236019534158215614666099114932966820970144881301354799691964254934096988931910682580023898861225797641062961561527374533005042621881218406678207160145071750074998642023767532582508679962809260092032939243488201065424048336250641508986964549345704863248251589095033186339847745091672245640913353777322928547394815609889068996948120410939847116690106919102144542408449845150371328913652724179610948557392341198432696098153202849293459642250270876839743637724153770945515546703286692533706697635693317446450981369337470261043563971136050622258615662696719180548114583135316895021443637702421477933079215612772823658651165603581611340574497065471167198063415314005924886298372800803198717188230008990560960339840257608942969767427121922664392402381036964637104419461283631272583100549065701268603902338900753111273843856057374535697248624786476101861568223918840367264263019960434344412360244576638840939937468786429740525613181430864384884863494652981851001078860233232810148787870301416825300670316071033136727260768018427899644952121089960642692612070911898741964158403463015297833362463428450799165717311209712589632493083112707791151382142732356236761245553611017098581526293333084300376966853755176399339258614911957832156431326514363604037161990356225943617787972182741595231464259266872505717426099003197998688691880705909928033335798248107240320413118877201573002693202114673291787727100096676519417119579172851950820643588948434022485042176063992890942773338864602680700144877929853485385101166269745508887513131104102692642363148087867482420693291544840411553812825880668763210379404100081294442588076351093379096931600237390260310211077306451280343169459531875577425400015232616065347638781299265375752667441138493538371249261219606429278079405106304122983963583007847934947376455732856105906903593668738512879656828424773960649700046473049875334827816496699775124888105695011532951463336704906343925627266408233711188669619376796138126862555909355601529244911320087831557574002550399033911229213548540089673129322581228198501130253550712525321671453177632622454595087832384051412731249931921410342046094688889317953851809394845246028143167257866973140236844396986265922414100966789821533966013936675825401505333079760250429547385353446831017971469422877086009609240605389451247245241631668866840365431355549979816321768421070966081317987516847655869699396060984264625864486295159963651)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece386_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece386_q852_oai
