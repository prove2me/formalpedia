-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece678_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:48:45.90198+00:00
-- url     : https://prove2.me/submissions/3eacb19f-0f90-47ea-bb99-735f5ad15aea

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
private theorem piece678_q852_oai : Chunk 38441015164 38464956624 :=
  certify 0x11438e5d6521f7c5c46280443ca492b925e38bd020002a00006594148ea11018d93579201a3a5eeaee1c757389c7030b6a2c381c06504c38a02b80ce6e09db2a48521cb02e8eb3ece66374337a010fb196793b18b131f14037ab643495cfd4948d38e6a805514e7b3fe23dcb8f600099ffffc677a7223f3aec2dd7ee5819c0b8cdc7d10a40b7b32c0117c35c634eae9c7d0d96059027e567f0e7459444700abe41f51607b5a13e892012b6209c4c5b3e0f99b24010929d28f61dd2a8a18e069eb0ec16f0663527c3006813f08f2c4d451a6180e7709c7ccf054f52d0c0e207a015496de9825860731a9e30fcf3388dbf0062582dff088dcc0c7e38063ec2054f9d0fb408772c0a927356daf7414329d648191d39bd60b898df8fc03e07afe3c2634140d3e480320afc3e4131cab900cd6a1db77d582af5f8029934d25a4f2bb1a9b25dd500f9079118712170b79ff5ea77bfdeaef5a2f40365a06acf69899e0804b73ae0098f25494bb6c66e3e1d88d7f8a4fc16d2ee280c4d8b776fa1c1cbbd011e9e738008226d23686581e116ee202d9b8194c100509c33eec861f61c89bc5aa00208036a265f0b2f45b6d49776179b8c95f9200427287d68ac3ef2f40800257fffd433250e6ff5aca55f08e015e2cc54ed358ab7dc302f74604195ae681923ce580697c573d9607208bbb4900a48f99d96be5f19df807aeb63239bec8c31fc500d6b9f15e500930f339abe46d818257ff60f01985eebf03f7abc5dc5a42a7b9596015959082886ae48bb020008dfffec6eb3e4fa2a2bb755239206bafffd94474ce2d8ac700c5593b4c49128be3be38078c31992e629dd5c031c01e0758474f6ed14c58604bb975232b5e1021aff4b03d1035dce8f3c71a5f8192a07536d4ba3a6e1bc903c36a204581ab9db81bb353dda59d9d26b70c029a064974ddb3ddbc0de40ae061a5fa68ffdbd06e3f800217fff93ca6b5bcc71a1759218e039d3711caeb83ae0b3c700c436e4afcb5e0041ca38042b04e9f4137a4ffac500fa85b04f98553b99ef59a070740ed1c9f932fc01f2403fe370fd525bd915e80cb6ddb5c60d9a80a74503e398ab8c46ea42ee618100040ffff19223959154b88e7a8c5033271a0e6c4d60c45ee380666338e44f23c14e04503b90bfe143bdd057df8075605e5caa129d6ebef93c0553bff9fffae80e1fb8e04000fbfffb4bf56c40b78ce96bf73cb01696dc29f72dac73b4a3819c46c2055c8b4f665450200079fffd39f87178b8495350e18a05b8fe4f6a6f68fbc32324024623c8bd9d0c1a151196017c95d206e52600f0304b01b070d72fe6258db958a019376886047246d43832403b09a48910ae8bcd088e027cecb63bac2c8c97b1408001d80010800047fffa80007800058000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 38441015164) (instOfNatNat (nat_lit 38441015164))) (@OfNat.ofNat Nat (nat_lit 38464956624) (instOfNatNat (nat_lit 38464956624))) (@OfNat.ofNat Nat (nat_lit 767969485487688071782100991936474613154045018207181546690143915752112883643489945610517863257602681867234753501002068764252737686204833186361571972001035652683939612679727104678003800330167662026879925600078433822040580493088315736684544640693227961715580324557406363559044664734975908694920202619865327206524808353258022078147358227793883965374044418055764132201037335362059791994653669093343073369795070486150023348214085608113823440345713361387772105143818511913509343227155109498669650127380554858995703580243186198882408925503940739559838148321431641730454189045483127464275810251982798112243081530196982781801111176314057978253579300890947727521311741235147504413636476725539520227188691949979008467304838579548239308053539655236413079886299286054513620791067143552816610907825621557175041249400898502411625062118353016923912961300604841870564723318529424527199781125140516757414191357294279611822576679886765852204094098908537562593990417641786983925521988940224458258639373357795980057964694017688054755749922471536613868441512626871836192366157138265543957678282021658655468920969596332202239856703760149503774442401805495891976756043192094777223603822903271237217015845808724896912375862386491272542093606885259052962404022794178692029132138151000301634346358599463984085226425001505815051401131313362659027119919372545085763393881095794209481687459171359212300261791240038424991747710026057080596835076889857409793237655335695697210552951689282093170731774980066499352136675449168389625919394723594413684388241097347729056114455872326807932861015860489648167958800280068018378531501117936165532068145144987273980413203047584149219679195562956025409638406000722582696619339043614119776551539988144701197280165090724327352565195206446515331213613116238235380642378079909405308342639497830987039029578805013350800243229625586353184534708949594249637441450244648684648285634102569846250542016690766094538722772589991627731236176488202708346753283231169565941809320618216017800324000847426033323370647030900821210290974014650464960615519967617831898112350774360999646325071376699545971446703145709289592490202363618201918513659946719887901428609014441477815166961587875175016283067497366978117657389840064603067713040964667364970367408271258791483002784894021598590524352433090135778259816448243189023303149545022576227838171731489392942139075606636321144224054540888716264011710438215466900862508427902985) (instOfNatNat (nat_lit 767969485487688071782100991936474613154045018207181546690143915752112883643489945610517863257602681867234753501002068764252737686204833186361571972001035652683939612679727104678003800330167662026879925600078433822040580493088315736684544640693227961715580324557406363559044664734975908694920202619865327206524808353258022078147358227793883965374044418055764132201037335362059791994653669093343073369795070486150023348214085608113823440345713361387772105143818511913509343227155109498669650127380554858995703580243186198882408925503940739559838148321431641730454189045483127464275810251982798112243081530196982781801111176314057978253579300890947727521311741235147504413636476725539520227188691949979008467304838579548239308053539655236413079886299286054513620791067143552816610907825621557175041249400898502411625062118353016923912961300604841870564723318529424527199781125140516757414191357294279611822576679886765852204094098908537562593990417641786983925521988940224458258639373357795980057964694017688054755749922471536613868441512626871836192366157138265543957678282021658655468920969596332202239856703760149503774442401805495891976756043192094777223603822903271237217015845808724896912375862386491272542093606885259052962404022794178692029132138151000301634346358599463984085226425001505815051401131313362659027119919372545085763393881095794209481687459171359212300261791240038424991747710026057080596835076889857409793237655335695697210552951689282093170731774980066499352136675449168389625919394723594413684388241097347729056114455872326807932861015860489648167958800280068018378531501117936165532068145144987273980413203047584149219679195562956025409638406000722582696619339043614119776551539988144701197280165090724327352565195206446515331213613116238235380642378079909405308342639497830987039029578805013350800243229625586353184534708949594249637441450244648684648285634102569846250542016690766094538722772589991627731236176488202708346753283231169565941809320618216017800324000847426033323370647030900821210290974014650464960615519967617831898112350774360999646325071376699545971446703145709289592490202363618201918513659946719887901428609014441477815166961587875175016283067497366978117657389840064603067713040964667364970367408271258791483002784894021598590524352433090135778259816448243189023303149545022576227838171731489392942139075606636321144224054540888716264011710438215466900862508427902985)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece678_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece678_q852_oai
