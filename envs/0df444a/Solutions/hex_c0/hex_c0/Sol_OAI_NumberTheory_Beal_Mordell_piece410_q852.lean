-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece410_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:39:34.770091+00:00
-- url     : https://prove2.me/submissions/6818c517-d384-4aa5-931a-c3c25319fe67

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
private theorem piece410_q852_oai : Chunk 15347567240 15351213380 :=
  certify 0x300078fffd832e3118f6c0516a0b11c0e5d00888eeb2c298ae5960794fa8f1ed27e630e10cb00c1ab11a974ed7d3f7b658074eab740fecbf661ba490382054023681e439b489201e5692840e48286f077cb0264797142f7f5ad548238049a8f1f3f5f62abbd01162aede6500847a2699200fb2b030b02025e0bc300183a452643328d1b06381a645c98cceae28aab450244886d9cfa095859a2381d754951ef9e7d78150c0f4cf74ab822586cda08114a813e9edaca21d1450257d2fe35e1b8770c1a380757570da405bea67ac500b9666457d5be21bce181d0966802bcd68e0c70c0a8de83fbb31e0478c228184aa2e635bc5dd1344503257fa430cdfd6c296181ad7bf7a7a8c940c790c09542eb7e2b9bf10760766a58ca5a3d2ce79040ceec5a1ee847862020814f558479c51142dc0f1c8cf27730a85656679606c222b17cb2776f4bf038e4c0e285f59f27203051fdfe67689b7720c70321db5743bf927717a02719e1380a5356689a99cf7640d0dcdc2654ad105c7fd872d3f0993a2f8b4b7c775f4b31fb879029c686914c4d5aa54c0bc998debb273c96d4c06b5481cee3151f5c7eeafbd296775e8cb59c503444eb470db3a08720058dc834eafab407fc3039d51a4295d437567a058f8cb45b6015b2ef40d2f4fc289db4cda571a96067075bdda76e3d15bf038cebdb126b4bc57e379205f22354bdd82bae43f009958655bfac6e197a06099fa85cb49a24d3a4f34039947b473da03b0e7e07d147d435b665acb37f9340e0e0fee1479d27cd7e03834d9374f8fb6d02347039279698297db92dd81b1ab699324845d04fc0d53d894201da321b7e017b354db048886caf0403019643714fa4f737e0756761070b2b12cb30408d2fadf3e2e780956081c24acfbb4afec679c10095eecf6b05269306e18066e2582eadaaa1a190c0909f2db8658e81b4f8601abbe477a2c01e917c303ce8ff4fb13be8bfd820585d1dd970bfca282430319791eed2cc0a9e52180abe88de7d57c982750c0307b2f7a5d81fbf060804b113b2cbf2267c2c10310c8404d55ff4d012180142bc536a55d0562d0c00bd679dd891ce4dc81000b4fffd7000b6fffd381aeedde9feea1e2f472c0b1fe452d179cce226b596029ed20b5ff6b348e52b24068ca856dd50ae9d00e6480058b7ee3179cb41c8c50351874cc5dae5bf98463811ace333bd51f6baf41022ba42de9aee30786e180dc54de2f8e72877e410352385d440e70bf2d7a79a01de8a2a20e2cd9def408005d800307fff57fff080003800018000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                              exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15347567240) (instOfNatNat (nat_lit 15347567240))) (@OfNat.ofNat Nat (nat_lit 15351213380) (instOfNatNat (nat_lit 15351213380))) (@OfNat.ofNat Nat (nat_lit 125633619780800967387698558483426109308505156766087430472705260534633922620446665116278694395290182215796399702562068350267476435507858665719211241961213976307922367865027520399673677026881738599501398394476693386036859938499580532612988792663378249518144473004785024111191432755759477495686074383002954798263831491788152904626301937938217980332220928443523782009063684045896049905400912928926957482699925014509884523862480207080707330623574804805432912616231353930106346451136548462836977666015723923762102330610764106593342267895708208926189293047339687832948044100943849688975795309220742587700906961045570514493347137347138794731558400532150052501760051057628012107710977238408995773047739705889652743874213659600868582693666988623362326255477433754202198833454607109406427322214110552822716334119173327095282281262551785961168979733994377274424848659356449945947130570820251591242918159811601035809158292438736008703448406889214430825165865451451013370691635445484068659191402909505826738583475442238822175383376574544652767071005165775429932119739284465503151006105912297751781931100576231113573719982646416770360895092228382528689490559793762525935054518300535840018938632388925490304628392975098630373840349197274909565687835811179442147058454900452848384426969102173184091902178711269415139403317130997160040528998738504457263135246693876521207783742987906598172730821885893227469567820060163820633040626368482501011213250815753427991942603701285006398618099692678095593879361979806842776842192875519816305613896350686296189898411752421669656034277533363964121920254360003527716535733388426829449607839549851993968717989125841647131349501636875462807695205688780000314791639828422179037367673180998606370138594751100522865388390925560855511912443850670355437930589118761861485658520956346310162733760432279937721996723888614264476495687564215522232594416993779546491210741503194136276684087984033210687626964133211654263773613070481537891140596891734271575090204779953865345348074143486367060136971125217528034494948336030815601396870310653055961850825337847879699250949050194776273962793436896307047029726231452991714009453228697176312988724149375273844177265201888208255437061120781852907442463133493518662460369272835) (instOfNatNat (nat_lit 125633619780800967387698558483426109308505156766087430472705260534633922620446665116278694395290182215796399702562068350267476435507858665719211241961213976307922367865027520399673677026881738599501398394476693386036859938499580532612988792663378249518144473004785024111191432755759477495686074383002954798263831491788152904626301937938217980332220928443523782009063684045896049905400912928926957482699925014509884523862480207080707330623574804805432912616231353930106346451136548462836977666015723923762102330610764106593342267895708208926189293047339687832948044100943849688975795309220742587700906961045570514493347137347138794731558400532150052501760051057628012107710977238408995773047739705889652743874213659600868582693666988623362326255477433754202198833454607109406427322214110552822716334119173327095282281262551785961168979733994377274424848659356449945947130570820251591242918159811601035809158292438736008703448406889214430825165865451451013370691635445484068659191402909505826738583475442238822175383376574544652767071005165775429932119739284465503151006105912297751781931100576231113573719982646416770360895092228382528689490559793762525935054518300535840018938632388925490304628392975098630373840349197274909565687835811179442147058454900452848384426969102173184091902178711269415139403317130997160040528998738504457263135246693876521207783742987906598172730821885893227469567820060163820633040626368482501011213250815753427991942603701285006398618099692678095593879361979806842776842192875519816305613896350686296189898411752421669656034277533363964121920254360003527716535733388426829449607839549851993968717989125841647131349501636875462807695205688780000314791639828422179037367673180998606370138594751100522865388390925560855511912443850670355437930589118761861485658520956346310162733760432279937721996723888614264476495687564215522232594416993779546491210741503194136276684087984033210687626964133211654263773613070481537891140596891734271575090204779953865345348074143486367060136971125217528034494948336030815601396870310653055961850825337847879699250949050194776273962793436896307047029726231452991714009453228697176312988724149375273844177265201888208255437061120781852907442463133493518662460369272835)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece410_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece410_q852_oai
