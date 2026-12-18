-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece458_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:41:18.061424+00:00
-- url     : https://prove2.me/submissions/f1531954-bd15-4771-a7a2-47afe7072c08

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
private theorem piece458_q852_oai : Chunk 19094597544 19102112336 :=
  certify 0x67986f1f0cd24ed786181dddf9f166b1b0440fc0c6bf54d5ea2375a4f4e480283a860d4150881c41030878b66c8ff78847a03d1f6963d682dc87a3d2408002e7fff47b811ff5764c5f4de081fa0936f9e9607f23edc90084e622a9d65d11683a380e98f59d122a7802e2c5020fa2a254f393f017a00ae6f3ba07e27772f403493c87b70a118230a28137fffb9ccc6dd3b901cd30f6577893deff36381c7a74468d51c6c8efc0800eb949c289048a7e040023bfff9ea5647d38ad0f7436b140400c4b018e20b0d77b6481a073661f7bba4bb93c12c0f41579bf1a0e9b7ded2481e911f4bd7979c2f01b1c0b8ce1b58ad9e87185e248139559f3cb8e5c644b34901e9d50642faad50f87238129e6b54da5b1800a4101e69b8c0dda96182b18a04e279691bffcc28e0c3002f4f7ceeedc5c5a1f81d1c3997200b73d30c1028436b7a7346d298c8200d8a5adb82349c6ebf026673527ae5773e8f08a0319647c12d1af12385c70355973fcca231f437a073724891590954819040591c3805f98c4858e04f272c8046c040b3761b6a38fb1518db4259716c81deb629f7cd19bf29944a7c32ed08ad33991df596b9173b140278022616ea2935680dbec22d381863675fab2e281b99b3e6ce702f7ce691c019f8c7ce95fc58476065dbc916de9d33113c44b03028ee86d6e319117a04307b27aed01ae0a044700c8e9a05b46c175b811def99b332766f48fc0aa72d60dafd1a1c57e067aecfa789c7cd683f031d6db39e2cd3891a820621039c1a2375fb4a430025f147e3239b6c72003b6ec9cb4e09ac23f0200121fffcb46a9b62e467e6a0c6638125aaebf162a4d59efc0e58c7f34b10e126de8193fe7eb1885d1aeb50c0800497fff08ff09423fe779461088e06c7d54e5e61593fcdcecb0355b83fc080b06596ee65818595b27e180240202812c09b5671905a927df56c8e070c79bf6bab3b412ca4700be3a27cb022d8c5c2181ecbc10abad1cf81470c0e8df3df1289da4a0de2481d06d6219f6cf2ed3491c0d052fc8839c1b71c81f079d7ef4b716c95ec502bcca43255aaaa187ed6580fd89820d0084eccefc0eabf7253242c1d507e043b6c8bfd42dd6c63f009126940f55483beb82045eda0a781fde600f401bc563d4f70b4d41e8600368d21a692f4b730c3021db4dd59ad9ddb22218100094fffdf985ebf9408920a73201cd036b0425594305324838a06e1f61eb7611ce40a27240288ce46605a3b088d62818113f51aa74a4be8e51c08004b800317fff87fff180003800018000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 19094597544) (instOfNatNat (nat_lit 19094597544))) (@OfNat.ofNat Nat (nat_lit 19102112336) (instOfNatNat (nat_lit 19102112336))) (@OfNat.ofNat Nat (nat_lit 258576278230345715433543424273504274606126789881090013091466232680144540180298525255052702844257632206505984233675550321771407759288506221157925335203248100140209542598359402594791524188043287345023815282543370364246341797445481132853650516566369123153480885765391787532530967203880487948046163278529224545225086385135000912346450998357376628262855458181864271692160661907185656215776778850398255170553744626746126995250128659534304431649969622439923199914198404427070466844004839991845909457935518727491778371400249847435117388384864375506426426967419841159035884340983689037856253777423043359894966573990455623615035655889926982170314169199791885453751639125024836751112833421665099511265791452038830666659935474771327863659929522550899853819248228935436586844492106743844948044072962514569489294623919628872781961326501894061888712967796479059540463975726688331944492529779825502959319468150191636225013728601509010443323807448048297765890484589326081503086002981875061214845987212465831114446433262045413345410436884984637967233810523511619517546126148811303840788513011511222517542622601796988444109066342023394182836180098477313969085759450254480477802984703163924813426316415711346648598472905045928009093019738211577498762842689257621894009585909338367514468235883532901782615696450102748100008550442753890975745867129836648312674775987117026983916067817423197131405497234038469708005358850462642652327134207929219940224347283233334346783187082164546453994769474870419277442205409414616826551857755249631061769105088531982911774056857629958277844987222078979375140105159255448986453685577433245687143967604325812433428516612190158716436560986112232634900867685904161019869138880417722825275338245491984592704827169141989686322595843182249637273971697508372929871453745489541265196632519576811612224036792692681216278106149041693230471317828758614543792967553540469246246173123189673700368384578957006311963472074848732771914173456832395751988997364824344898776675393556359158679042325945897586036575393618185137754312277141774236264929717561778665208726693794603876177992605857672921785673304205474010345399494700569927281934747356086742063176010716925375545666980844658217776117146723357142953689222540101809602564) (instOfNatNat (nat_lit 258576278230345715433543424273504274606126789881090013091466232680144540180298525255052702844257632206505984233675550321771407759288506221157925335203248100140209542598359402594791524188043287345023815282543370364246341797445481132853650516566369123153480885765391787532530967203880487948046163278529224545225086385135000912346450998357376628262855458181864271692160661907185656215776778850398255170553744626746126995250128659534304431649969622439923199914198404427070466844004839991845909457935518727491778371400249847435117388384864375506426426967419841159035884340983689037856253777423043359894966573990455623615035655889926982170314169199791885453751639125024836751112833421665099511265791452038830666659935474771327863659929522550899853819248228935436586844492106743844948044072962514569489294623919628872781961326501894061888712967796479059540463975726688331944492529779825502959319468150191636225013728601509010443323807448048297765890484589326081503086002981875061214845987212465831114446433262045413345410436884984637967233810523511619517546126148811303840788513011511222517542622601796988444109066342023394182836180098477313969085759450254480477802984703163924813426316415711346648598472905045928009093019738211577498762842689257621894009585909338367514468235883532901782615696450102748100008550442753890975745867129836648312674775987117026983916067817423197131405497234038469708005358850462642652327134207929219940224347283233334346783187082164546453994769474870419277442205409414616826551857755249631061769105088531982911774056857629958277844987222078979375140105159255448986453685577433245687143967604325812433428516612190158716436560986112232634900867685904161019869138880417722825275338245491984592704827169141989686322595843182249637273971697508372929871453745489541265196632519576811612224036792692681216278106149041693230471317828758614543792967553540469246246173123189673700368384578957006311963472074848732771914173456832395751988997364824344898776675393556359158679042325945897586036575393618185137754312277141774236264929717561778665208726693794603876177992605857672921785673304205474010345399494700569927281934747356086742063176010716925375545666980844658217776117146723357142953689222540101809602564)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece458_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece458_q852_oai
