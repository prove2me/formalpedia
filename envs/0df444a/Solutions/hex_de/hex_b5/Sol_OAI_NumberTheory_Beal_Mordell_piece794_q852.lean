-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece794_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:53:09.987568+00:00
-- url     : https://prove2.me/submissions/5a257436-1a80-480a-a131-6c2c81b87e52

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
private theorem piece794_q852_oai : Chunk 56443973320 56561464520 :=
  certify 0x1800067fffbd5c8c347499971684860516b4a613fa4ff1afef2403d3a74c6fbed23ede810003effff50004300008fffeafffe300007000043480274da977e7280512c0d2d6298ede2ae9f0fe9e6810001900005c05838e2998caf74d9b2c030cc926b1766dc321c8e0084e3fe454e695a7704015a0122204a4e52a636960553f3a69acb0e77f11c702000460000b90caa4608c00655f82018247cd4fe181e73f147020005200008b5739f51126583f2446581b48f2507c497c64acc501ad812e9db445134a039201b70b448eb27709f8c3020005a00004394f14b14ea0ef64cb9201ff72b89a6211a0f64ccb030b51c0985228cdb810003100002b6b5853ae85413b4bc500b2373a44d309bdb546380429abbda2088f1eecf1c0d19723a86214003c7860608944f8c11b09d39314080019800016cbf7a806c1c92e1e8605e3ed3f0fd63aeeed0408001a8000137136332934c7840638e0119f1a69a0021f66f43034258726addcb2f0b8206833c30cd591f974b040fcf3388d998d4f1860810003500002021de78f045863b01c50064e2208b2ec88e5958a01bae5b68f2a845da1bc7006e60b1e1e76a33d7a04000dc000060942bb96b023c737040efb325e0b8c72873b864806e658d4e419eea339c5002a21250e4582f755e18039b69baa3a046b500a3a215c0283f0bcf0039a04000dc00000054a6b2d93a13fb3032408a62b48dd962b1e2ce2801a2486ee4bc9b189cc72c08001b80000261a0dfe169b6c8fa539606aaff0949d10736e40218b5d52de0edf9d18601f97a53af24e5cb6fb140a20faa77d8772175e810003700000b9a04e995ed08c9aa9c901cd75d7a937505ed78204000d400006707c614a29774ceb0402f78502aead6d5d9162807115a79890c697b903213d8a9207413ab782047509607c6112c2c95124014dcf8510b51fa6e04000d3ffff9c2bbb3f6f09f36fc52f340c9b370fc595aaae8e0805b894d1ddbcf4bf81452c08001a7ffff784e2e0fe4a255abbb64818dbe85d914fea7110fc9008ce59ac44ec5f02ce592077493171b84205aef40cdd2ad7cb3b65f0def8e0664e7127b007194bdc303b4b9d1128c46bbee78a04000d3ffffda32dc1ac7aad3cfbb7cb00cc6da2a20bf56a4816381d3813c976491249d5450200069ffffea422ae8b685d70bf18a06d64d70a5a67737db040d1a7df7ceb2ce657602396666a86397960ceb24014984fccf6b9ac2de8100034fffffc441a612d968f71d1332c0caf0759f24e0091a60801d7029d853762392fc08001a8000a8000f7fffa8000380000800108000e (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 56443973320) (instOfNatNat (nat_lit 56443973320))) (@OfNat.ofNat Nat (nat_lit 56561464520) (instOfNatNat (nat_lit 56561464520))) (@OfNat.ofNat Nat (nat_lit 20384520447186075891885110553487551397424716985901515493990637005090942070289268847404737174422894563110742779419592258603959098307905946984655366524551500494207617974030113053888724500599786245962035503903876031823536942446847501724650269368867554960634405190135863367675146781218950294730312974460475605993212061701824499699566535947801191299513673234812211531256852228321640052509032186978851268049467712169353332078318634185095018760158044727618389137396330289147310565833780217574886963194478162945796315246849043664473975947346201624132426161974796305897533090555289638710330877249946338064372503617505032200380866533155575611753061400402742751510959208628984092427607665359697827982808580543854812850139600587417589147477482886364198551198394937800330296587873913279662657111254985459980019404801303274100101786843107751799076528596156949709261858313379723855926548955003766847685832886164642118575425499780609488752835228134568766027186174596576470965305389066027342299229617735904090630527096792714425199266815386596994139388189938868279132223040828880396841810701485154542541180735373985983756563793128874277124944469318103199855009683889258141936187015979797207704592051948029881109629896278833628111971401749040947945808461336189816283722791433301875174378415383856325109847081237235052876012467343366086197475551517305964882869019927729401210651504206912301922178289386042474164824535900262734458346585918548317794706359298174346184599804515724977309339211179241890665990812126212830234530912513924204240438329540372758907243042722195097470328031057679033850727631700184896612545809017624635001186208905713313884397725926008870540272332223564432256213546049222055274362316465668395392560840674310113192807100703009921077737340702302429283110687250209012345006999399000417258147882877929846004741589780542599495410131437402581811398998309442414372833114066679871152031032566433542534646835053698502969326390882345478773792973407147024023172427667430414933188657774022654036712938198570332675384906571029790174888097563751926029409333932293564415992058303125980737123074702922170714067898309220751234271742230976239643581475353744466819651782327366287475917653705809919844157504762534934455126360808734395871021768225661191404064700057334266691321870) (instOfNatNat (nat_lit 20384520447186075891885110553487551397424716985901515493990637005090942070289268847404737174422894563110742779419592258603959098307905946984655366524551500494207617974030113053888724500599786245962035503903876031823536942446847501724650269368867554960634405190135863367675146781218950294730312974460475605993212061701824499699566535947801191299513673234812211531256852228321640052509032186978851268049467712169353332078318634185095018760158044727618389137396330289147310565833780217574886963194478162945796315246849043664473975947346201624132426161974796305897533090555289638710330877249946338064372503617505032200380866533155575611753061400402742751510959208628984092427607665359697827982808580543854812850139600587417589147477482886364198551198394937800330296587873913279662657111254985459980019404801303274100101786843107751799076528596156949709261858313379723855926548955003766847685832886164642118575425499780609488752835228134568766027186174596576470965305389066027342299229617735904090630527096792714425199266815386596994139388189938868279132223040828880396841810701485154542541180735373985983756563793128874277124944469318103199855009683889258141936187015979797207704592051948029881109629896278833628111971401749040947945808461336189816283722791433301875174378415383856325109847081237235052876012467343366086197475551517305964882869019927729401210651504206912301922178289386042474164824535900262734458346585918548317794706359298174346184599804515724977309339211179241890665990812126212830234530912513924204240438329540372758907243042722195097470328031057679033850727631700184896612545809017624635001186208905713313884397725926008870540272332223564432256213546049222055274362316465668395392560840674310113192807100703009921077737340702302429283110687250209012345006999399000417258147882877929846004741589780542599495410131437402581811398998309442414372833114066679871152031032566433542534646835053698502969326390882345478773792973407147024023172427667430414933188657774022654036712938198570332675384906571029790174888097563751926029409333932293564415992058303125980737123074702922170714067898309220751234271742230976239643581475353744466819651782327366287475917653705809919844157504762534934455126360808734395871021768225661191404064700057334266691321870)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece794_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece794_q852_oai
