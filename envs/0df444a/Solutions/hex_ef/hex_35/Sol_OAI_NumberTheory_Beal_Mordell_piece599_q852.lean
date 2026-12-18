-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece599_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:46:04.5982+00:00
-- url     : https://prove2.me/submissions/a6b2066c-a680-4047-8d22-8d5f855a8ec8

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
private theorem piece599_q852_oai : Chunk 30521387085 30538130948 :=
  certify 0xf9cd379102681a5fdc300e95315535d6c69482e3808d4eab8c64d26d52b0c0e23cf19ca7723a26586011a839530b0996138c300164958530683a04882007fcc18a0fa3391070408ad19ac8dfc93128c669604fdc3513e49d5054f403b82e283614b430d4899601b48977032296b9af40e8097fb9f46c6c7ac2d96045fa2407c4c9cd6ef40800298000a800378000926d212d1419648564fe480b7a89412ae0161a5fc500e2eb5d9116d62a03739201f653a47aa60117fac3cb00c67024310ea66974879206f2e0b73c417298e4ac7013cdeff71aba1f58f663803f935c43ab269ec36b1c0029c98959817d5c1c62819432ef186fe0e88ec102d6747c21424404d582065bd76dc64f0b0a8bf00a41c4c010b9eda88b7920470737d449648f11bf00e524be1240175dc35379a054dcf06d37c3f85766b240d2fcdbe706be13287e01581b94dd0855eaf87dcb00d510a666691babd79238072e17a1a7ffd94dafc0d2e11ce16598dbcc0b8e001a2bc2b25336813b00e65d3ac611944a8f163809018e521201b83d60c50194378f53a4057808560ff8c4c84cd28b0c00023218a98477803f2d59e01c4f43a372c8b76e3e1f18c5406a27e4b17a281d8e25bae03e006e70c50086186d032a42bf7205ed097013172aa348c30069ff45a54ca8d979dea27805e7c5dc03e2a534fa000de00022000de0001c07a113247fa49ecfcc6580cf5ebbd1144f434d871c07bfebd388964614f9b8e046613f87f5aa48263f032072ad70ba12dd21820038e84c847e819bdb7c7008ad0112b83e1577bf1920005d1844613a0a81ec724081299c3102dea3ade8075a0c6211472d15d1f1c050600c6f23760029258c8f1403a020ce39350bfd58b6c4a601ff444203f71b6bbafb529152a09586fce9f6381647c9b3980f56fb1c1005e0f58108d1ac079a9e581d7bef3500baa2866fc0c16b13c18d430a69a58e060b524806f4863b700c990c6fc28369fbeb5f2698014c93364408ace4de083a3bcd78e3453a38051b6871e5de1adb8fc0800368000580035800041768d89f74fed43b59c9602f62e25f514b8e43fe1cb0067169ad51354062ae6381be20eb39027a5360231c01aa405e3ab035da5f8601ce04dc9c8ca74d422c703d9846a30239a8b1f8207ff6f3ea51d2d75a30405d7a654c88e7e1733f8e02e4201b460d19bc5bf0302000cfb12a62c677d920559c5c5d99ecff54f40a20a520639e1fe5498601216543020f6decbb0020fa9cea7f5668b6e181a99a0d1940501b500e9882df083939f87dde58058d9faa34755fb1bd00a515f64430b6ac8654c5a20090b1182808fcad38cb41b845f805014bcbe4807d626dd519fc0144b0c01787aeb2644cb744a5d48f1ee805b66d6e630e4f4dbf139da4650e2f889f8c3468818cad0e31dc6ab5800348000380033800308000b8000280004800028000980007 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 30521387085) (instOfNatNat (nat_lit 30521387085))) (@OfNat.ofNat Nat (nat_lit 30538130948) (instOfNatNat (nat_lit 30538130948))) (@OfNat.ofNat Nat (nat_lit 1414748558423072120404551270346154026056907815091127217613548015830921671014885619176151249701340562691792198040698055718442135992047980666489641891595358540283342342464236030878431885066378596037231988416855383454573148758829620669593991402857013864784174080648261893230964562619866354274267993487188544882732926869180031410382331861296023346894992495703859456311059961454303919671359917458321044338806844820760103326253657206319320975690383580357482327664046131112689050829081386468954016159793284130266973511535172587263310711747913952830542214616273150607545307588615262891562280535865497669015378002340550060594642341820364647575225884687836710833716091587914018910150093585127874632765634532168225501684396475017034333740605843932183484616027919682570871611863648865289329203809526866071894511196924759229293470803792669111882653075410023729694511696384872358351419555227464645140504991071854603948925678795286202833306735851183107603839979146069923797549203886726170690863639442055119651582628696022845000496426732688851511185771332201231631225596036173404201179564132676699770780578279295507712413475804480925694630120150498937915809682205908144383626366234842759472727746820002442661899042443343886028342834768875318524189738629754478331638548684337598190259896616447421040069506408482251313056741244203213113706496189698736833745283600992081667494842475191352427238153495143610809299332299673231606512727860867964178203743618935482898851929129800287349787541206191598260633818645224975811054458815920872386705965183735567404402131231313800442356174107438911528792915203137195968053951531720924138459569577885696017779161347686651505407419386432649191070500903980215208793789859440449618733542840179290877010088740255119503755523820235990639185313552755113219467691948371756149147579223091820301506108806058500692678357681993161664780751310895145576811856608181136622394909274813319520300511104663793275184963201823801597768515085892418462888582944460808222023898374294433331604841071279611550304294714047529283310646802422419936336008829180460291443267193315871689829894377940253026252419822797155195260764238168313962118892157426779884479035357554939769995527294095678403290297731394249607603313296121863733469365362284779733893718963980043389752180181246392318042894226388500885202967375520568294905392224570264093184017493534514564782216154167074902827530865778460037025907171336778515612936604658147340493775254700477662937578835802774170654694372938622923470964202407087700180012623200263) (instOfNatNat (nat_lit 1414748558423072120404551270346154026056907815091127217613548015830921671014885619176151249701340562691792198040698055718442135992047980666489641891595358540283342342464236030878431885066378596037231988416855383454573148758829620669593991402857013864784174080648261893230964562619866354274267993487188544882732926869180031410382331861296023346894992495703859456311059961454303919671359917458321044338806844820760103326253657206319320975690383580357482327664046131112689050829081386468954016159793284130266973511535172587263310711747913952830542214616273150607545307588615262891562280535865497669015378002340550060594642341820364647575225884687836710833716091587914018910150093585127874632765634532168225501684396475017034333740605843932183484616027919682570871611863648865289329203809526866071894511196924759229293470803792669111882653075410023729694511696384872358351419555227464645140504991071854603948925678795286202833306735851183107603839979146069923797549203886726170690863639442055119651582628696022845000496426732688851511185771332201231631225596036173404201179564132676699770780578279295507712413475804480925694630120150498937915809682205908144383626366234842759472727746820002442661899042443343886028342834768875318524189738629754478331638548684337598190259896616447421040069506408482251313056741244203213113706496189698736833745283600992081667494842475191352427238153495143610809299332299673231606512727860867964178203743618935482898851929129800287349787541206191598260633818645224975811054458815920872386705965183735567404402131231313800442356174107438911528792915203137195968053951531720924138459569577885696017779161347686651505407419386432649191070500903980215208793789859440449618733542840179290877010088740255119503755523820235990639185313552755113219467691948371756149147579223091820301506108806058500692678357681993161664780751310895145576811856608181136622394909274813319520300511104663793275184963201823801597768515085892418462888582944460808222023898374294433331604841071279611550304294714047529283310646802422419936336008829180460291443267193315871689829894377940253026252419822797155195260764238168313962118892157426779884479035357554939769995527294095678403290297731394249607603313296121863733469365362284779733893718963980043389752180181246392318042894226388500885202967375520568294905392224570264093184017493534514564782216154167074902827530865778460037025907171336778515612936604658147340493775254700477662937578835802774170654694372938622923470964202407087700180012623200263)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece599_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece599_q852_oai
