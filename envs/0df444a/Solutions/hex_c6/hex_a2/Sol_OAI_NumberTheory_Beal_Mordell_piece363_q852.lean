-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece363_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:37:55.615897+00:00
-- url     : https://prove2.me/submissions/a47f00d4-23e2-4eff-abe8-ea0df50698de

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
private theorem piece363_q852_oai : Chunk 11615569192 11617349224 :=
  certify 0x18000a8000252a6c82fce6a0e5d7809601c1a1e05324f97c1e9140fdfb9aad9e756387d18e06e225c5016393a9c5692407456fc1a261b9feab1e960134f09f3eec1e81f384703281b5073640b10bb1b920511eebf2fa85e106891402b80c541d33b567cc86035082f5ea2ea8413fa32403d76a8eaba7f67582080d5ce7dc27b0b4d98b2c902a0746ea363438c72f23817e15d46871c9688fd450278811002e52d6b3a38a0723b1b2d730133a18430162c432c645eb7221d8a01e01368d596e6ba3191407e69255b53c0cf49be280c8725cb9ba82bc3900f9f6524d511421102180d6e64b30c0c581ad70c0d3db21af8ab84851e80116574cef57e426efc0c82fb49a5a939ce1e80c3ade0a01b7b9881fb1c02fb3c26b71216f49e8109bc9375efbbe03e8a92c090c24123c6ea5f69e289602641b1432f4a85d9bff240553bc5e30c3920776009c39affe7f3e237004e1cd7ff3f9f11b81105fb87253aca100f0c053e0fbe51b0899a15d80b3ae016c5865a8d570cebaff37c7ce74b6569e1d810c2e9d7c3ae841390049786722a2d9fcd48203ba56d98f714e8d40d3a8edb1f1de41902081a826de2f9a3f6703d01b685f5adb3528c76fc9201d58f07955bad23390402704bcd8d3f5c16a1532680f6d00ff013a928dbbae2cc6d6978b663ff16480f0d5675786d6c91c41012a3e7afe5793fa86002b6981865dad493da2934ea88fc91be22a7cc21f8007f1a2467549c3500a2511699ed73902e2180434053829870bb7c2c31a58148fd05a8628081458cb25aa24514f79cd00d8761fbb1ccf996f1234e6526b0e2853e8293c0320f063eeb3038ee7228094ac9e1062e4dd5a245017cb1bc444b1574ab86e73035b39dd5c232c0353b1a615ef571707e01c4a278d673da9edc53587d703412353473f4f11b7a5b9dc9ee8498ce2ec0c838f90f19b35d924ba2cfdfb7b60d403aa47a900ff5690dbc52c2a8092e8b3f7eded834f63dc1d68a9ab2466591c6781c6cc6fb22631de2ec047c4ff3e8b986b5eed0279ae024e23739c969c6d39d693a7eec82882efa5766810a96032d717b33f9ac500e7647d84e8f237b1f802b1cd0244bfb30233c70b5500ed996223bf00f5b7487a83025f85d55ecebc9020ec7ce4e8bc59994117ec2986d9e984c3002533804345354e97eb9f8b89a6055911c074bf5cfc5c4d302ac88e01b28cdcfc81eafbb10401d23fb053b7746cfa5b6688b601695bdbd46a0ab0e3d3ec8db412c62958619fa8a60454566eca5870c3539849ac54b2b04127722680cf0759032428c08bee0551e2a7c95788a014f34d81082a26dbcd5b089d0c8c0e248037aae58e2bcfec6bd006f55cb1c579fd8d7a0303015f012dd4baf2f69db0302f4cc9806aad566c0c02625e949387556b0301257535fd413b0300f2a5424cf4241cd7ec50a69f14a51893c0305a0c07f1a8cd8832280a3feb6ee1cb5e3500dd873755bb70c900e432bcb2028ffadbb872d78d3b1fb93e4e5fb20781988c9e04e0f097cdaa88c330cd9b8327a9db6b872280b20dfd53624b0d913f55f8856b1232180762a4358a2494aa569104f9df22345325806ddfb70e3578bb2a4bd7c2ce40040c00003acf164153faa87d5b6cb01e30cb64eab37b507636580ed42453ffc8192ce8712c039ee97848b8d8fc62d648064ab75f9cf23dc1070c06e9b86652ca19e16552481426a3ec630151ba0a91c07444ba8cd9c30d1686280a7546c61e3a5c55654501dadf10354a154274b8a02a88b163f4cd0a78e4301b7a590ed88dfb65661802677fb2b5bf99f111c500f8b4702620014a49f81db9db14c1b5bcfc35dd2c021817849c0f9a07a478e05c748266fb1d436e408007f8002d800037ffff80003800018000480002 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 11615569192) (instOfNatNat (nat_lit 11615569192))) (@OfNat.ofNat Nat (nat_lit 11617349224) (instOfNatNat (nat_lit 11617349224))) (@OfNat.ofNat Nat (nat_lit 743374142743123556607543736985169835814332866461841826453083712737480909291641710388135649562153792048651244982499260348586493910810918083872926141638386790846430609562166452318897246395984001362983957867450742198833174719466110981239425698392601332755641539662272136807357345878362843161947838581928386253224389396232794460934672876134091041760769867469686238790319182866793828197189491255732130914004003085973564571787503446799694242351998865760347946016375555980356271915185296409193258433723150095426387130028270829605386080684349758221095132563872582529001602050221000043957084795592187629218264482364160635879756981532263505573358167579368511065080461988728247928691883553632405376020204864447359734188175926506974843112317638806862420031467651576985406216983177577586603394043276624784940071097620385665477593762139762648377001617111002612885340988127913650081643096381546872012755251011812765593879579044768463274816384382695909550572230211927711992372786904543683976816772397495699189319716801932101045583187000880813260377157797017027953385658572238574710260918659766703505790123674375042285334129300934831266730327271068857510190709148800657276847420945741969826893846534734736655535799951073637995424413610297998119312415404962849411563643008432308656063084061550640861282337388609898901690427855623927810710943563596288841014580059870454314557164042659943293936780194685973356153479185027295644138933476969079651668126364602533079663219754597080302858702366653366917295801720810219575147894048973105646385854565886882525098582809577338741901595118914965201926650088540856063467863539161844388706708022223282881048749861612858801557214594944346057102610790797403506761004584122667855180607835739443451950632750358488957283109353412261718280698183436873490101384389578842292794294583718699260896365179479982414270028987456548010141957753561227210049289343649127416690484895267951514677145577816950025544497836562986323889848338649568895671040660186923448811734782538736951633270864488185756749131075251528540832744984666454960427290841293133314698909224682775822576485751061726887872294470086191246105330490322394681584410646536679946153589133850939202436450713295324791545446706828834074106940578947892762569862762714284708933449224827402715996628580233756921210771986945171464184800021368954510617184784392280347726069974142739522307781985591979967865559991469227711215627671491247378386907853687253606016801403390208760576555551358012817031101020871859668051716130583794676928303959950722999731303687159247870432541326873168441748965859387714028907091362799523625989621980987925330848614418323459740896959962594394187551511724174264242212203012231843793928704329372239093762125696555224511135333401153185262098848505052403466562870289734028952698491447770872586102105602898627074762354892127268564545747085815755941239838532598405544388235041972069068552915862864485105755535711570269924207044004481808060864504849485081731174332711610372568324068711604628269620117144919528915996147940683847356345019858852265507612317854677006081249608921599040609442754552276144451707068461528284572468404815820865023202206129733411832691522505880324014383875356789052456118827816634080685325635647780143123818758724531186095220691974870269954) (instOfNatNat (nat_lit 743374142743123556607543736985169835814332866461841826453083712737480909291641710388135649562153792048651244982499260348586493910810918083872926141638386790846430609562166452318897246395984001362983957867450742198833174719466110981239425698392601332755641539662272136807357345878362843161947838581928386253224389396232794460934672876134091041760769867469686238790319182866793828197189491255732130914004003085973564571787503446799694242351998865760347946016375555980356271915185296409193258433723150095426387130028270829605386080684349758221095132563872582529001602050221000043957084795592187629218264482364160635879756981532263505573358167579368511065080461988728247928691883553632405376020204864447359734188175926506974843112317638806862420031467651576985406216983177577586603394043276624784940071097620385665477593762139762648377001617111002612885340988127913650081643096381546872012755251011812765593879579044768463274816384382695909550572230211927711992372786904543683976816772397495699189319716801932101045583187000880813260377157797017027953385658572238574710260918659766703505790123674375042285334129300934831266730327271068857510190709148800657276847420945741969826893846534734736655535799951073637995424413610297998119312415404962849411563643008432308656063084061550640861282337388609898901690427855623927810710943563596288841014580059870454314557164042659943293936780194685973356153479185027295644138933476969079651668126364602533079663219754597080302858702366653366917295801720810219575147894048973105646385854565886882525098582809577338741901595118914965201926650088540856063467863539161844388706708022223282881048749861612858801557214594944346057102610790797403506761004584122667855180607835739443451950632750358488957283109353412261718280698183436873490101384389578842292794294583718699260896365179479982414270028987456548010141957753561227210049289343649127416690484895267951514677145577816950025544497836562986323889848338649568895671040660186923448811734782538736951633270864488185756749131075251528540832744984666454960427290841293133314698909224682775822576485751061726887872294470086191246105330490322394681584410646536679946153589133850939202436450713295324791545446706828834074106940578947892762569862762714284708933449224827402715996628580233756921210771986945171464184800021368954510617184784392280347726069974142739522307781985591979967865559991469227711215627671491247378386907853687253606016801403390208760576555551358012817031101020871859668051716130583794676928303959950722999731303687159247870432541326873168441748965859387714028907091362799523625989621980987925330848614418323459740896959962594394187551511724174264242212203012231843793928704329372239093762125696555224511135333401153185262098848505052403466562870289734028952698491447770872586102105602898627074762354892127268564545747085815755941239838532598405544388235041972069068552915862864485105755535711570269924207044004481808060864504849485081731174332711610372568324068711604628269620117144919528915996147940683847356345019858852265507612317854677006081249608921599040609442754552276144451707068461528284572468404815820865023202206129733411832691522505880324014383875356789052456118827816634080685325635647780143123818758724531186095220691974870269954)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece363_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece363_q852_oai
