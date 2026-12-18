-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece228_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:32:39.621819+00:00
-- url     : https://prove2.me/submissions/71dfaf45-6dbd-4705-9769-31d32a703a0e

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
private theorem piece228_q852_oai : Chunk 7560172624 7560773800 :=
  certify 0x98b91232928ceeff48acb0220f09296f0222a2df81bde173feaf9dfe8bd02e32a0bd12a310bacaf65819583a6465edcb3530ac90365f7b92fe5eb06ca0a3818f2885bc8d91d76ec08f12918ddbe6fcd6228e03505fae90866c26bb00aa7940589ba27ae768a008574cb6fc7346b7015d5cc9b38a1800dabe693bb20093c1b82d49817b6fd6e3bdddeb2f56cd4404676b20687c94adfbd48b4e3ed56c135da3be0281b4c2680c48a73fbc2adc500fc0ca07e1bc427021c93179605142cc11d19e6e795c303264c178295132163906580bf57adf5e0e55eed1a539d503644b2ffcaabf569d11d8fcd14d1c2a15b71405925efd8b46b2d980fb673ae012898f805c95aef2d265a930eea7c19b46ba781252ddd9a639599cc1c501555c965de7e14ce58ffa0aa05b0d1a4f8fe32b2baf97e44cef093f2fa19e18195ce77fb07a4bb7d79f7c8719b27c223eb960648c683afe0c63323f017e9715ba464b95c779567814f384668ab8acd655621503e3132b3818a0459b5fdaad78903af406250b12f7a1895a908196069c0d78a0424b2fed6a26739907106e076b51339cc83883702e3f4090a9e7178e8f5067e4c85acd6153ebaa79ce649ea1184bbe74aaa18606920ac3542a6ca0b5cc3a16c7254b946381ef0f3a13ea299e2afc0acc8ab9d801c93d97f3c1c138c44f474c6e6f3a184aace9ef87e448081a581a557efca9a2ab3b8e7f92168654747bf8e064c0f662f0d548b29c302b66b1bd876686d9bb842f4edcff4fea9a01390d98b11c1ec598de0eb63fa88c4cba575ae07c218e1373f10db6f6b022d4343e8234d4eabc69d4aead8ef4bc6cc33d46e847966b3c5fba844a7d2480dcda5726ec1acd32056f26e083aac3e18a062441e6051baaf33dadfb53890d8eabc153b4981e5550b07591826d63b401c992c075545bda911cd86cea9e1db2a0c3014c4c50327f1ffe1a0eb7b449d55e9ee58d25afd5f27cd46bb4a56718021fb6935a2c0b5e781caa691dbfb28ecb7c0e3e1eb3ad8afef8b6481895cf334ea491502fc0332ccc2be1aac5166a281931615ff9bb3277bd03998d6c80f7471355769205d32aa49e84e38fec7a03257af4b0dd52f518ca709b1dd49ea8c17e3f6678a67b10b4c03926ff7bea58d65d419b83f1aef973cd8f9240b6233ad5242bb42863a53faf8c30c68005a3ed5c886d4a937254532d748753402e27814889d17d1e9deb4e9bf550e8179ee75c9c8a581befaa4bd81fc893afc0aca85c438e79c8ec883b54af9d542281f3d0d67ad6a6c6b4e40235edcdced5a9ae33eae02aa93e262a26ee1642f18d0fdd07ca47e5811e2190dd7521d1fafc0b309bc9a263da9ade59ab42ccba01a7dd6b95eb0c57bce2c5c075ee77e9490e995d99e04de6edde9a8dd6d3ccc9b0a6936c403ea9bde6816976be29aeb7f56df00cff5f5f1d77d91d97ae244f56956ba08bc9b0aa3a0c9d5c1ad502be962d74501c81b771049da2fdea9e6d2f9ccd00007d3c72b43baf65f804df4f563b8c2ea68399cd01e1c8dc02904524c9e18067531e9690e2bac0ebacd031fa7398b3de6ae032181b9da5aa0456a43ac8074d029363c1d50123352082a9e6bd86276cb07508d828695d2ad18e16d10bf14ec2dc1c9a0145fe10903e0a636f2d9db7c5b0c3557471ec9a015142ab0708db0a8b040a89e6408885272896c8b0f3b70b2b03f035811d0016a34a914438f4fd9fca73f232ab9b20173f809cd88fbcd3e8005b7ffff9a20eb4377116cc216f6680e11736d1cb438003c1034f6c6990280b5659f8a04926c6333f149df28774b029d1cf1657b8a95ed9e92079789896391e1fb5211408ca6c0034a747b42d78e07908f27544ba46f4d0409efa0b9a389088fafa28078f6eed31ccabf18fc08eb8d1c1bf962dbee982680683551ab590efa8d5432c0800c88005c7fff77fff4800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7560172624) (instOfNatNat (nat_lit 7560172624))) (@OfNat.ofNat Nat (nat_lit 7560773800) (instOfNatNat (nat_lit 7560773800))) (@OfNat.ofNat Nat (nat_lit 177752611510761909277522510397546938545280094325307882034048390307048953559170749844796792751086096950676329031058543248603400388808876393331272630626697822681719476170860200039970533822277069211142616779813766286623903751769312921327511617090921864242879540895795436015790103675380491927564914723042973633172650041008814789864192736248345808840326437151671987807557402578722976499972655536568245697119676477616033091609933131034399876124494306487277134432377639201764479677113501430540975440226412381136923458837470648186635788934868172163017282571275393207796498793086475273576290283429684047327784202924727588319484747251446772077212348831226810688236054240798167493419468724566822360377225402745604527267958956706652242913019519573300314795650152563669474328445923301143101020262327375223075051748420024342812857469534952367777915295511527111834379491305422680967180025446592854001671122348057383547846821272465385151587730841516609296272028920195906015545035524391401409241773745826195790346505418044332587356246074401537511167281829418645894766167643608661295518464550704409099014565246379697244886036040799425101016632301020556400605785012075810820233660297372301903006240161669139383969476970499870428611241775663751778071004121669104643126290065964395043394695190261152954339173104404393345934838199802751279146725228238129173517601926292774072011110332873770064294659743307641201933176064874745044472077239859758544389139222742293615324579460923386639377795853312009096894699331618167593538958661879848968681807162248310557655587764024786687715521761498338692429265404471876930792394921629415762531322342893402971283915610470039825369636058406566416480095456351023014242389797139096576903534031657017400536733164873689338911481712743913218681840747633604686696874195544393703852535343726781883719139258032071067371773551882682394609407935024917061730817585988948221658845857214126819060852873545084704476386325077746681742447334970313502174884915521305815076057072019956830665123206773138580616966511748678277061524258960840467425927369514527792077843243755651840902846768777417294691273354145108561563443405577946995520001519804219994858852223599023021975135240969347629370941015248253007631866171401092773312731277354611661955234083035507964084900555649975131835200488391100756513538883327917032699132343157295708748473496500985922655776978018539778638822257207367128437487733085613666878271383452750030485840297540827017388738011684590866102403730299406047582998731950699797790478047147905262770829006053720831670913572230954630784508785294663244137912389913694832034785458159742229516352670682283430865638874568756826798974254436038152233234489070673845603058519255284564356668154374337339544076586679528769671592539510482923509935133517875362196363146627013293032416365106210047228425994774301795423049170093390354228064244123338578067147077356585160074596881243118991669686691358602657958557643873243835717770684132549359877658270938337013294953623260490114871468023716238143054147399535980677057371005847300902900062403485079752480239245647604508101936592607696075814466694445179362214856736770207088343881884007699048539007069183853132125553608132532570101479777544271565343962195509533921558282693681422801151056816803918918129397880437581030390193458703154657280657754281043166040843054171588949276485853767610860319260679898515636225) (instOfNatNat (nat_lit 177752611510761909277522510397546938545280094325307882034048390307048953559170749844796792751086096950676329031058543248603400388808876393331272630626697822681719476170860200039970533822277069211142616779813766286623903751769312921327511617090921864242879540895795436015790103675380491927564914723042973633172650041008814789864192736248345808840326437151671987807557402578722976499972655536568245697119676477616033091609933131034399876124494306487277134432377639201764479677113501430540975440226412381136923458837470648186635788934868172163017282571275393207796498793086475273576290283429684047327784202924727588319484747251446772077212348831226810688236054240798167493419468724566822360377225402745604527267958956706652242913019519573300314795650152563669474328445923301143101020262327375223075051748420024342812857469534952367777915295511527111834379491305422680967180025446592854001671122348057383547846821272465385151587730841516609296272028920195906015545035524391401409241773745826195790346505418044332587356246074401537511167281829418645894766167643608661295518464550704409099014565246379697244886036040799425101016632301020556400605785012075810820233660297372301903006240161669139383969476970499870428611241775663751778071004121669104643126290065964395043394695190261152954339173104404393345934838199802751279146725228238129173517601926292774072011110332873770064294659743307641201933176064874745044472077239859758544389139222742293615324579460923386639377795853312009096894699331618167593538958661879848968681807162248310557655587764024786687715521761498338692429265404471876930792394921629415762531322342893402971283915610470039825369636058406566416480095456351023014242389797139096576903534031657017400536733164873689338911481712743913218681840747633604686696874195544393703852535343726781883719139258032071067371773551882682394609407935024917061730817585988948221658845857214126819060852873545084704476386325077746681742447334970313502174884915521305815076057072019956830665123206773138580616966511748678277061524258960840467425927369514527792077843243755651840902846768777417294691273354145108561563443405577946995520001519804219994858852223599023021975135240969347629370941015248253007631866171401092773312731277354611661955234083035507964084900555649975131835200488391100756513538883327917032699132343157295708748473496500985922655776978018539778638822257207367128437487733085613666878271383452750030485840297540827017388738011684590866102403730299406047582998731950699797790478047147905262770829006053720831670913572230954630784508785294663244137912389913694832034785458159742229516352670682283430865638874568756826798974254436038152233234489070673845603058519255284564356668154374337339544076586679528769671592539510482923509935133517875362196363146627013293032416365106210047228425994774301795423049170093390354228064244123338578067147077356585160074596881243118991669686691358602657958557643873243835717770684132549359877658270938337013294953623260490114871468023716238143054147399535980677057371005847300902900062403485079752480239245647604508101936592607696075814466694445179362214856736770207088343881884007699048539007069183853132125553608132532570101479777544271565343962195509533921558282693681422801151056816803918918129397880437581030390193458703154657280657754281043166040843054171588949276485853767610860319260679898515636225)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece228_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece228_q852_oai
