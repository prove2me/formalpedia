-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece857_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:55:08.115668+00:00
-- url     : https://prove2.me/submissions/da2cee0a-90e3-4b3f-b493-dead933138d6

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
private theorem piece857_q852_oai : Chunk 69101615956 69245344460 :=
  certify 0x98dc018a89c489d44df2400baf955149e2224fe0803a52fcc09b7d583e7c500ac53436d35627374f8a04000f40006c0010c0005db48bc197f288864de14b0078f1d7d7e87db39ce1806428e2536a38598abc92c02fde2b3ec922be117724807a721e48f5d2e0fdbfc900f84d3a64ea17fdba829200ae151c3bb5e2419b7c703705980b70dd7c0f258a03c4c1d64d9c844cc3f004e01664f9acbcc6eb8a040010400054000f4000412ce38c89754ab417040cc08b42b6b2de7ba60812c770824dadfd888231c01386dd1ec988790017b96010c26da4b9c3e7e2c632402cace8dc0b129d497e014e56a1470665a1124c703e09884ee16bdaa9961804f95b76c914b64377c502000720001a0006e000108244e90cd44f5999a63819403a8be659118eba51c0583189e77c2f106f88a4803f53211d6338c5918d1c015bd9415a82c05a9798e02bed7028769a0abf54300844a09ae7224a91a618100033000050002f000010da93f53f656cd3c4232c01bffc9f3ea70e10aa18e03f1b06c0ace4b2751f14025f3275574c858800f333715a43327efcc50316d502862c8f6dcb61810002afffff00026ffffa6331e4a2f45c0a504174d00de2fa96216bb418bfe3818859aec5b3289cf0254900e9131e144069f439f819a64aed23040e07e0e490200049fffee00041fffe7e3f4883364a576d7a01676966aca16b35fec303118b936d00d1763eb8a06fb09b7e6dfb2a92f40341faa38521b82d71ae4806da3c519abb9930ecc501ed2da7e9f586ce5d81f9d1e9949b30266efc08000f7fff78000e7fff53237e6b5e0b449d32de48010489efb3df17a4f1749004d5b0685c92e23fad2380cf45c8bf995af7aec0df565340e6043280238e040006bfffa40006bfff96d417e33e222aa9977273408000c7fff08000c7ffee8000d7fffa0d0ca3076e966df88a6480765a29685cc14bb265d4d035de155c62cc450038201674a2a4cf8206c76a47020008a00059a5697721e115d6d708a0734e91c2043deab436f2408002380014b04f0d16be422078758e01a449bae4486a035aff240e9976d1ff419114a186013ad9a4fbe856132972cb03969bb10fe1a53006763810004900024ee551daa6475f3ca1c503563bf0078918af489e380cb575cc0500cecc0263130f556fb1962a68e0199a1e9e337b67165bc702000920004776ffb820504af7566425806358fb1dc982c34ea832c066df833aca3b2973077960483e357c769203c9d1f2400114113255b8e08508605a490ba6ba9fff2e40506012feb45065a2f321f04030fbecb0d612f777e08063ae05d169187baab71c0800238000f095b884af95727fd9039606088dc84f4fcf272b31240247853b77fc01425ec64800434db34fb39e7971792c0d51cc239ab708652722805c6fb62e89cdbe07271c08002280019800128000b8000c800098001380011 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 69101615956) (instOfNatNat (nat_lit 69101615956))) (@OfNat.ofNat Nat (nat_lit 69245344460) (instOfNatNat (nat_lit 69245344460))) (@OfNat.ofNat Nat (nat_lit 13851478195619605219673723167717370346754555918051220669261674168122756889336193731988388241166894772226656125179662962231636219967267136243878564462540966010798946149238398049806656661898194755085730005268142678132658869455541840112271979275847213982404402232621297608572455207300043708517853946166969018550339663406422126564944909927063856741829430112607246853088633168936527623941687092743840561473707489985834613917990554505903094033211162347582953005198651543265848541690699913069099860245797636894731075595048513404056927744441015052181329913550117827978818099004519975052898296393556947365512194960686658010993269391752340055439727540956513117994192430019714492258333074382605323793419554602854401416825033107702310500327895803494614520814923236299744254643242009696489440544745430310889507465778906374972523772920348885931360148138897366108833245335787821354228998637240867223253897571561100505203765838355867057838758927372507076992244234571124086382729849926053726983418171337879678837286942537258668810844925459599904446312038938918270418293408283679015698652387350627289614890985088034271380684480985443832632171495780732946057453887438637989150038070919103694584119083093739036105108389413765895010792926692225836161579060804892555735415366696329515046776779144956481365391339977195610834332806090418357992500875753763035230289902521512147852916169232975733080538804986410470803820309215859418771568653011839295667201141482013896955476897198972773741961837625023013101603603737142747719340592256277555034880233801714495995741834108651860321454732886447290237297388683790699679882809134059699772249864096947714221517095444289634712565547440248872549641109410965417944361519363250478815231856094808908530932464134329067013764646128993847570890180736309154260766149725475478043871932902711841874811784452230719166330259256735153343660663881245807341476862612063266446980348342996817631460151267327591894497808608760571601649295766187631424464984347579691664296448651313164440055223370654615799591176824367101018094268534054540184723498482008751699676895979991025695421977024900062435730162540638745651765782503352943381392781967709757981219598600498641681405443807544587628673744738643939203991342672543750029202034750848656958881846448214873325736420572791593348858399942546764137623204532245510533582828805361993748704747715444436925004863530526489206773811390714938999702037273769366149024917841303616462318591124584038206206165954050800731236817260405589089255521700691784680744342022258705) (instOfNatNat (nat_lit 13851478195619605219673723167717370346754555918051220669261674168122756889336193731988388241166894772226656125179662962231636219967267136243878564462540966010798946149238398049806656661898194755085730005268142678132658869455541840112271979275847213982404402232621297608572455207300043708517853946166969018550339663406422126564944909927063856741829430112607246853088633168936527623941687092743840561473707489985834613917990554505903094033211162347582953005198651543265848541690699913069099860245797636894731075595048513404056927744441015052181329913550117827978818099004519975052898296393556947365512194960686658010993269391752340055439727540956513117994192430019714492258333074382605323793419554602854401416825033107702310500327895803494614520814923236299744254643242009696489440544745430310889507465778906374972523772920348885931360148138897366108833245335787821354228998637240867223253897571561100505203765838355867057838758927372507076992244234571124086382729849926053726983418171337879678837286942537258668810844925459599904446312038938918270418293408283679015698652387350627289614890985088034271380684480985443832632171495780732946057453887438637989150038070919103694584119083093739036105108389413765895010792926692225836161579060804892555735415366696329515046776779144956481365391339977195610834332806090418357992500875753763035230289902521512147852916169232975733080538804986410470803820309215859418771568653011839295667201141482013896955476897198972773741961837625023013101603603737142747719340592256277555034880233801714495995741834108651860321454732886447290237297388683790699679882809134059699772249864096947714221517095444289634712565547440248872549641109410965417944361519363250478815231856094808908530932464134329067013764646128993847570890180736309154260766149725475478043871932902711841874811784452230719166330259256735153343660663881245807341476862612063266446980348342996817631460151267327591894497808608760571601649295766187631424464984347579691664296448651313164440055223370654615799591176824367101018094268534054540184723498482008751699676895979991025695421977024900062435730162540638745651765782503352943381392781967709757981219598600498641681405443807544587628673744738643939203991342672543750029202034750848656958881846448214873325736420572791593348858399942546764137623204532245510533582828805361993748704747715444436925004863530526489206773811390714938999702037273769366149024917841303616462318591124584038206206165954050800731236817260405589089255521700691784680744342022258705)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece857_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece857_q852_oai
