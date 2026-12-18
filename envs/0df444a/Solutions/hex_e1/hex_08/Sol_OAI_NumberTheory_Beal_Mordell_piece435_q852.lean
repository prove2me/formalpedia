-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece435_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:40:25.872866+00:00
-- url     : https://prove2.me/submissions/f1e62cb8-e8ee-44ad-9c2e-c87db1eb4f77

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
private theorem piece435_q852_oai : Chunk 15526119376 15530955004 :=
  certify 0x2940daa003ac65b7ea11c039ed079f8269abc5c62801595e0b68ed0ab8b971c03fb56fc91cb54b776016dfd76b896583de2f47003a3fddbe7ad286a218a05db01bb95cd52bcbb025b4feed5c69360cc6180b7ceb396f8e31a8c90c04dc0e78c852200cd7e059784d84ce3c47b701311335734c21e3878206654b53bc93ec41310407a7d979498fc71a77e01afbe1d441a65e91fca3340422aa3e2406f9507e081d396b79eee6163a3d020018e00072001d2000660afa02923cd424385f65807df6db959187643f4b7cd00880af171f42191b80c5b215d5eda7846241013cb939e5a9aacab7a033e735b5b7613921842cb00e99e784584c953e77be58051e4609c5714f934064900c20518e0754af105099207dd31b535b4b88f6f405c37b234a54135b6f0e480104b60ec9ccc8546df1c09830dcc076919828e0805f0c78524b165017b0c07912c4965f0a8d988c8e01c7a32766696d7e1b4301f43b1a89652df9a666381aa7c3e1a4dd35f1370c05dc5f0f29a3e31ee8e280c0c05e57eac23361f7c8c2281dbd1a8f32685ff6cfc0fc6b48dd8301f6cca0804b620e9cd76b06f8c1030e3bbfe025ad4f97a0547e615d67a840cdc15240f96848f9ea4be865e805676e7e646e17575c5c901c2ed73d92f8f40f582016e3f32fdb29e9b5365f340b7efd48da33174df7e022cbe5b1cd3a2f3d3f011ce34889215ea1e5ee3808be44b55354faa549c5030ebf12488be75897a01f8643ad78b87f53179cb00dda9e14cce714c19f80261022499abb64930b1c03f5330c8b6aafabde81bfdb751b327d31001333b053b30bd4baa49202604ca69f79333dbb003e93cead2651cb46ee3809f3bce9b306b16dc05060283009aa63197874a30dd800c4ac4bcd9ba4284c1035dc8d021c674ab77a072c28f7d3e7ff8d4080074800178007380015813261f1c914089c449e681a07fc6af8d335e335852c052de63fa613fc25c218e680fd74f746f276413c1f8cd00aed027fd263f59facee581d5088126cd1843eec061a282a7cd19fa93f646680a91369151d7c167db1d2c0374b7f2e915d147e2bf9603167805a991ad106b06cb03f5d7859a69888882a792025932fb9295dcdd787dcb019ff92344e9ab974506380b5d1e32d946632998b1c0bdcba96290b2c7854e2806589be2a7fab047249490211a8ead2764290d0563819b59856f2b1ffecb8c501982880829283bff469920720609c764fb3b9d32c7029a00214b71b539d832380a0748f493915fd6286c900a5cc9e8f1ad9725da6380eadb7e9a7eaa113ff71c080072800518000f8000980004800028000580003 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 15526119376) (instOfNatNat (nat_lit 15526119376))) (@OfNat.ofNat Nat (nat_lit 15530955004) (instOfNatNat (nat_lit 15530955004))) (@OfNat.ofNat Nat (nat_lit 42359047825645863003649480288625609838238201803872548539673513743999301082429058044891827416658007364096223045921686697136820224372865696031622009959546375581113472679707745055251564761918827863334501303921055047807754749183827744327866541324435668284752044097478061407380698257046628313499949768326267183395442796333395343334690572186176893600147477711578230393873179497366369561517978453581805460899710579098726564253336931350019295853893097166913586116446971717233761766779183463716192445305559837885367213438381310833171610964905679558643757807929051462397279358084655584300758214802978260718250190520976047940216185464328146956856711976060845122499197088018676614297857553969896956651415447050563441400101176491786874273092279438003807452210271760445233407487239135221231155685297493672349718575220822413439542567519191897963391916543120287410492086373981986900340472689703546118945109712884926273570609260372211147597414813758575780565093093913389422172137193178553429655508179070762225800155706162601939636389730778632574192924031498897298233445503218295143777291744516963975086861757262630637257623688187344639487276505123694786483629835268334515886863187284357439013599541592392909482181823286133957499531558569156778099815223514352477434673142852883110540514727779318111986142188428402198710480112518566168368589051764592174080827633162694031812735342642186248957313197044888202984082349707548663973739476691388336316941721515292152833913760527229606055179196749808099142580422938467917750835385447744306525703230771920015973689700220602170403720830701186433352573747923571820147172184282034746107409426441232285281631504850377273791462500407463690616143575467784155918731548342045259949652120079623173799373613787526683072936626627827125615556990608859715482885026573807809741389075978840764944586023912860184959259998032293233908704520015153841329374089313351270230230945841913199759464843235849380299527319555241163872212915639081159529387101558594445377086704591509013561958945535448102863476246219786299760612453628297107643808041762907427574089610268030347294345074109440694745734229969198519004549932743778257655926678083856627710594594157745868058924324251082515814479159158315269588449910178978972177174218142814774388743423077300735341140380040622327020104420163587) (instOfNatNat (nat_lit 42359047825645863003649480288625609838238201803872548539673513743999301082429058044891827416658007364096223045921686697136820224372865696031622009959546375581113472679707745055251564761918827863334501303921055047807754749183827744327866541324435668284752044097478061407380698257046628313499949768326267183395442796333395343334690572186176893600147477711578230393873179497366369561517978453581805460899710579098726564253336931350019295853893097166913586116446971717233761766779183463716192445305559837885367213438381310833171610964905679558643757807929051462397279358084655584300758214802978260718250190520976047940216185464328146956856711976060845122499197088018676614297857553969896956651415447050563441400101176491786874273092279438003807452210271760445233407487239135221231155685297493672349718575220822413439542567519191897963391916543120287410492086373981986900340472689703546118945109712884926273570609260372211147597414813758575780565093093913389422172137193178553429655508179070762225800155706162601939636389730778632574192924031498897298233445503218295143777291744516963975086861757262630637257623688187344639487276505123694786483629835268334515886863187284357439013599541592392909482181823286133957499531558569156778099815223514352477434673142852883110540514727779318111986142188428402198710480112518566168368589051764592174080827633162694031812735342642186248957313197044888202984082349707548663973739476691388336316941721515292152833913760527229606055179196749808099142580422938467917750835385447744306525703230771920015973689700220602170403720830701186433352573747923571820147172184282034746107409426441232285281631504850377273791462500407463690616143575467784155918731548342045259949652120079623173799373613787526683072936626627827125615556990608859715482885026573807809741389075978840764944586023912860184959259998032293233908704520015153841329374089313351270230230945841913199759464843235849380299527319555241163872212915639081159529387101558594445377086704591509013561958945535448102863476246219786299760612453628297107643808041762907427574089610268030347294345074109440694745734229969198519004549932743778257655926678083856627710594594157745868058924324251082515814479159158315269588449910178978972177174218142814774388743423077300735341140380040622327020104420163587)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece435_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece435_q852_oai
