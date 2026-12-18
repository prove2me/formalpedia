-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece239_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:33:16.920424+00:00
-- url     : https://prove2.me/submissions/68c9d6f7-e0d1-468e-bb77-1635ecc65b61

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
private theorem piece239_q852_oai : Chunk 7565635048 7566149824 :=
  certify 0x346191061c8073eb210c0399538e6b0b9e5ba8e6f90ae04a11b3f696f3ae0e3b236b209677a067c8fc42681a0d1754fa27830ccce4d5c4513a9e2bef92580ae7718662783ddc3d00fb30705f179033e23c7ea98042e4a5e1bc23c8dba3208c384bac6df73208e02b6eae6d44a6a8d941a2c6fa62423c45a5817f4b6f33d968f4dc03b95017215b2954b41140aa801f97dbc3e898b34e03f880907e73d2e2e82047016b6b482b21b16377da20370f29648022e60dc127ff5e12daf94616c0bcaaeddad52a54d75f95e61143c99b391cf8961b5402be99dc510acd65c1bac638ca6bc205770407004fce4f9251a21fe30e2a6d5f6bffa93c0c0c54b012b983c430524805377039a59fb457614d0fe5903f209826c9f47cc71e1cdf3ea88ab25bd0215ea5303a50a0a22ab9461b090fedb3e5b18fb8f40c0d38451104f3fecd2dcfb385401f4500d7a888db9ea8baf7a003074cf827f98aaba1fd340023caad3414d9946b903b964b93fcfc30008f2ab4d0535d9eac386cd4151af2334902695ff4fdf13171e04a381aca37965803d019b4100f6bbd3526bd3e59d804813d9eb7fdbf6130ae054c0155122e07f6349a702db29536af4935ab2954d024b517e359509762c0c0858d7c0a989454c0c066636738e4d0850ff6bbbe65130fc084287fb5ddf328987e014e9097b69b50469391c5d300d795e5d19342cf71d81c3a8bf7f96c564214702ce850dad02d55e358a4aede2c0375b30c0361512585a4d463b07b74bb84f738c691340341c739b587b97f7f2248072413ecb5a8e2c644100b240012b21cf39b0c8e08aa069c1eb733d94d510f3e23cf021b52f5e26359bfa2a81dbc6094b0afdc34e4fc33a3f3bdabb60f88a05ea0efc623d42ed002186a7a3e429cef589207caaf9fd9426bcb5c75903398d05b882054862306282d71d640ce63416e208152188c1898efc4577d8094a9f7f59207dc185b0f0b731d1a4300057f3e1673d2df74bd30a205b6bf96ef63b94b6e8057f3e1673d2df74bd30a20398ecb7d26d7ec340f89262a367aa2e68764814dc3632eea4b0d91999b787e9c336a181df0a8b42a093fb4fa0ae61d7b3e08a381f0454fbbc7410143410010e306f4d1dccab95cb4a980580f2abe54d534dba0f72526cff2313ca14e960199aea308ece932d45aec8903bbc68dc5a181a8ab2c347ab1d29ad1a3b04d809d68e06a2acb0d1eac3235d93b6e6f73c310a9a015aedccb7bd12ed27bbf8a30debdf8b7eb34f00e17f5b340dc7097277c7ecb20bb2481dd9305a3c82fbd20fc010817642c2defe91c787814b6054b5bca35a5610ee3e3b1c823b43dd9a34fea9da606935d8264cfcab2d0a56324d194f1b29061819948f379a4facb880abcc7292e2e3adf8032fa45906a49813cc095d38197a1d80bddbc4a52a62212e91e4ca671847da600a7696f70166132d57bb7893983e27ded4fe7c4348192c03b89705e67959451e81b5238c8181449c964100cd18f7f87e97e665b009c32d8180c5b34d8aa4a18ebe3ca41828caddf023c1726807b330d21aa7a18db73ca41828caddf023c172681b448f5a270ac8cb314736d01ec4b796348600e4357043892c14736d01ec4b79634860651a3acc9a26a072133b87cfa3e354ad0529803c5ea5a124ae30f1fdef17c3900e426770f9f47c6a95a0a530078bd4b42495c61d5c38a851c08abe985f1256efcc8601599c5da1ea96b9c20b6cd99026ddc1ada526abfd302711471362c79d342bc29a0308e8b26ba0e25bf7d3240ecbd8e8bc8b78058918e013795ebf5821f33009bcaf5fac10f99804eef32f8ba98ac5bb1e9b159009bcaf5fac10f997848daf870228f89668af2d1009bcaf5fac10f996e7ba97cc59567b7bfa0bfd103b13a665cc7d57647c1c903f533aec79cf72c065692fe298855702246781c1eb9744f40c03839fa224d402246781c1eb9744f40e1c307e50d24c710756d4839700d306d3d5d9007e7243e5c57d9db7785a20496a0806e771ec4759d5925a63629806eeb534e368d52db507d5e3134e8d37db5c4bcf99502ec74f00c34f7be0cd45981691239660d1b408067675cc61e18018c0da9e68a9dc891ca1988b59a21e25a8870324002fd670fcc555793519926b722471f00022fffff5b17b5f0c6116c33e15cd01a1635898ee7fe03a48a043a51efc9e2f0e6ddbd240800c180092800007fffd800017ffff8000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7565635048) (instOfNatNat (nat_lit 7565635048))) (@OfNat.ofNat Nat (nat_lit 7566149824) (instOfNatNat (nat_lit 7566149824))) (@OfNat.ofNat Nat (nat_lit 574010555893086194503273368583440103808972063689018387877096997873617686848346837571842678792002773564191439952177401487344046385625490954133512121531705371135277603492260227391374652987045424015862432269536489067543005957837757229265044468124999833222217801614184140487076754575357340702648200317785386985870150269195951841652220076526229596615700410831297361370942503316657739785376596538110387707576583560246485918383586812929924898520010773986722783869366474380667630589600652999032284749680637546222541003873890349146339817525921870289579488711041453131541634181437798858166302403788092409593065002031657719176230348425196830183849139362824271812963611388070292266166467330214204909655462271180421191006948184929798626474468345064654203522455826001305234189818220465215685478687773038581455061598309610984825822343474930520245880167621270798265061891955357774779921922900638714842728190289404083018806828641528948885195420051320260294582639018496448022669111519788967490560537964020753233769687931730566880039717842806540983613400660922767412554882111819069229382586675961205089588649164479130413934563997592527720841950685356535407568031422305732876975913782983537726563504977205703375188430000899602754496102377349346394986099575868555170143285683266923624935202927669825095267195757125966189496043193243118952488034954048225857410000414829933628423888371028605561706917808525649152062508231935655914552034766975086365560454516414784491334819339806547296525010097613007779557497359390816099747582817312703084830042239906209834549025999144351446621103343794421832742091415541322997232308712294583860621049451630067067794009524981052468787165413635805485423501748251990056518739995594165194063985311958615091896159470231655614578997157835436626669480068655358234940563167244622143142451837497171953549478400031875931596202039002466932383667810439461128284365504690727195587045726719991589820058369227713821219494580413820404618769000240404221668845550762243697603678650092281867639290988138523263006742486837892868307050098401077272633659204413020462440304815931805413963682246924433216351355683792424352186729377325591344621775426681396319676205183053292378212003740518705546884507720798450981747727744147348749231151528838724735572123445261900612053601475022446439520138386905460089211533457539123136296010892533726249687513054477194909390181677622374821379197214337651275739524260717806511419016703511305608624153805458925845990379580212401110405871474881085174645361840658975449414163330948330943896890212271409238001015057784660737594826401623889700578555835212886524629842276407712240439067839572079525378976182160393102560463425847505403922900673663466456153585644818659301177376471863568822053190220285385551577552662283401847513356251064307552051024478077844568763125900105468301812205501063380947423138064718773945595805760120824059026375569111399024004023082557340233694959466409044078095182686798207849919214879489855963940581163467433347433214696895136082160930448301424136469604670449169443722776023871917914510916544428174998991792636906356797343274382069497329979519644116715836339565115634844799856691596742033625945071633210012826895725012168242375102972845883070898683065919512788837379169678236967156968016460271220260183279649265267634350028277200493111411598979780678622196795090824813238865789704045262730452620594739536790247551132163257520837731951565779467682991928103787644982959583228140171170181757915452064719222277322167050583368154301445993955024699382041865674488231411308110165586045978964970081992383005255410398539394516759037559280978506617031722303132594390862415350252608285653021876280107154793151125930533319386926755068844241831028178451702161490903353268506421477620711642582187972947859545088658987430550231450837062695033604883924466863767378331623954242472509441) (instOfNatNat (nat_lit 574010555893086194503273368583440103808972063689018387877096997873617686848346837571842678792002773564191439952177401487344046385625490954133512121531705371135277603492260227391374652987045424015862432269536489067543005957837757229265044468124999833222217801614184140487076754575357340702648200317785386985870150269195951841652220076526229596615700410831297361370942503316657739785376596538110387707576583560246485918383586812929924898520010773986722783869366474380667630589600652999032284749680637546222541003873890349146339817525921870289579488711041453131541634181437798858166302403788092409593065002031657719176230348425196830183849139362824271812963611388070292266166467330214204909655462271180421191006948184929798626474468345064654203522455826001305234189818220465215685478687773038581455061598309610984825822343474930520245880167621270798265061891955357774779921922900638714842728190289404083018806828641528948885195420051320260294582639018496448022669111519788967490560537964020753233769687931730566880039717842806540983613400660922767412554882111819069229382586675961205089588649164479130413934563997592527720841950685356535407568031422305732876975913782983537726563504977205703375188430000899602754496102377349346394986099575868555170143285683266923624935202927669825095267195757125966189496043193243118952488034954048225857410000414829933628423888371028605561706917808525649152062508231935655914552034766975086365560454516414784491334819339806547296525010097613007779557497359390816099747582817312703084830042239906209834549025999144351446621103343794421832742091415541322997232308712294583860621049451630067067794009524981052468787165413635805485423501748251990056518739995594165194063985311958615091896159470231655614578997157835436626669480068655358234940563167244622143142451837497171953549478400031875931596202039002466932383667810439461128284365504690727195587045726719991589820058369227713821219494580413820404618769000240404221668845550762243697603678650092281867639290988138523263006742486837892868307050098401077272633659204413020462440304815931805413963682246924433216351355683792424352186729377325591344621775426681396319676205183053292378212003740518705546884507720798450981747727744147348749231151528838724735572123445261900612053601475022446439520138386905460089211533457539123136296010892533726249687513054477194909390181677622374821379197214337651275739524260717806511419016703511305608624153805458925845990379580212401110405871474881085174645361840658975449414163330948330943896890212271409238001015057784660737594826401623889700578555835212886524629842276407712240439067839572079525378976182160393102560463425847505403922900673663466456153585644818659301177376471863568822053190220285385551577552662283401847513356251064307552051024478077844568763125900105468301812205501063380947423138064718773945595805760120824059026375569111399024004023082557340233694959466409044078095182686798207849919214879489855963940581163467433347433214696895136082160930448301424136469604670449169443722776023871917914510916544428174998991792636906356797343274382069497329979519644116715836339565115634844799856691596742033625945071633210012826895725012168242375102972845883070898683065919512788837379169678236967156968016460271220260183279649265267634350028277200493111411598979780678622196795090824813238865789704045262730452620594739536790247551132163257520837731951565779467682991928103787644982959583228140171170181757915452064719222277322167050583368154301445993955024699382041865674488231411308110165586045978964970081992383005255410398539394516759037559280978506617031722303132594390862415350252608285653021876280107154793151125930533319386926755068844241831028178451702161490903353268506421477620711642582187972947859545088658987430550231450837062695033604883924466863767378331623954242472509441)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece239_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece239_q852_oai
