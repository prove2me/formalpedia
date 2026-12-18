-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece588_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:45:50.993702+00:00
-- url     : https://prove2.me/submissions/e5a73a21-1508-470b-b0cb-cc739ba91936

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
private theorem piece588_q852_oai : Chunk 30206863920 30221275212 :=
  certify 0x72313495d28beaeba539203dcaec6ceee41692dec70342e24cda15f07597f6381ecd96cc6887ea1eec095b098ed1164dc192628064185e9e7f755a4dea52c05f8624b2cf4e89a220807dcaf844c543b8fd98ced100d96515c2e372a9b7ca0c05060179f0944ec0cd24c5b2fcf00e96a4dafa4f1715748a00b5a2968145a2537009cb0f38c994c3fe002b96980d8c009ed4f9abb623106caf9efecdca7e008d6d9b5e9b28ac19a0922d7034b218644b9bb7db750002b000010006300001b43d284d1e7a88696f1c023916cb0f8966ad8aed960761f9d7447d21df4bf036b2112e4c57a226c539205b91e2b7c4e2311ce7c702ef5a97d72c51dab5f811bf3c98988245cb9035d36759f121d65bb61807a4932d405bb8a22b0c035aa7f3a4c07dfc7a1a481e6ed5aa571e62c8bd03325aa3f3052f23a82792019cadde825033192f40c34eb711000d36d4c18e007dba7c7273274814949cd301d7b3a0d868469571f1984b162404873b1e2c702512c452b26b5a04a2588a564d6b40d450e32a39882c866d8e012b89eaeab6a0c86ac300ee6ad1a35e8a5971585e72eba01736131a1dfca843afcfe73c76f228d8c4187bda2057189b4e52939800317ffff800307ffff358a8474943af691f8606364138a9076d154bdacb01a76b78e23524954626380dd0c2e297d4a0d5f7fc9030d15cf050f4ed11861920788aa46180bb5352bf140d0121dd9fbec31d9698e04fa938aadf0e9efe411403b177371007d8f2d762810ee7bea2604b616e7c500b1847e64d91f8d55f81be61837c10d707f5f0c0103b4cc8815f90a57e05dab3e7e332f245b30402087146ae2793267f44a6814a81382e47cb068110b2c05ba38022ef5342d7607b98e4ff2e0859e65d84b032a38a91c32e9a415f8188377bf6c40f7be99fc9029fb599b2a6a5b372069249c972132455b70b24031dc615ec7a4384ee98e06034fabe1575f6a3b033efa9be606e3715ade3807a47028ff043397b1aab99b6c02d72bda0a027d2d75fe45b28b0f199067d1f14016b1deb77db4ff9b4c375dec8144fd78d2348e02dbfd5219bf6224fc7a4c1d9602321e8f17157291bb007d85c8fc4d850a8d6a3802a81deff16d3dc83c1007df90ca10f46ca1c7e6a9aa066e181e8faccddb6f3093c245158e720378206b73bad86372ed5ef40d0c37dec51403dbaa5e4819e4208e58a4e14c3d032f8993b16039b1ac89be78179adc12e26d74ffc5c50039f20bf3153801cf905f98a9c01f58efca45fa531828601d7fd07a79ab9c3995c62530195229cbadac505b798e9a74916d632fa2fc0af199f91c3febe55e806b70a6d19c30af75f5f9b4c0cb5184831800f56dd16f5d732b0d7307e573cb032fb2c076da5598400183ffffc00183ffff0f217ad8105f7bb302ecb00bebf2908b28cf505419206eafe8916e3eb2f376470385d4f1643541b37cd8a04a43c52a29c1ce64f04031680c8236c45253e0819b338df917e72a5beb1c035355cfc4c44079ee08073771e1bda17e09f5612c001944c6a4adfbb79e802597c0060118e74ac71c0800308000e800037fffb80002800008000980007 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 30206863920) (instOfNatNat (nat_lit 30206863920))) (@OfNat.ofNat Nat (nat_lit 30221275212) (instOfNatNat (nat_lit 30221275212))) (@OfNat.ofNat Nat (nat_lit 59846291084800399521907899281054102134762674653616674038172039166840491689668250304045640858364256600184439824224553612554207856108154844673540297557541769570317713300647810499244639180203053883928562897458166588239762415306303029722677983715206454486655432334513826079287080214826232193340873482816656005050572404317108458916208611521853394078448569088348368863902202579174800478078042868547418428969158024433358325952840267949540992269852178504561493887290949616682098910218413491825258927706888442204993008195063687587195941565869058232890925195596556712737663759995905098719593066413616627249151865688323938569656017668738585527858574502806802928745439601956771006867376099002820040274579675444768971292998316955336962651765401553193383005381959164955190039434158377910502250308164905136062482199871898662275895805627061922216241827146647431913014742447347999889686584272412890318590306112405428835886374041017258892144297628052157042995784787084443791630717189669533311675813212061821838638985801741504803272964185793457210192554437016492254212936741304856434234930937263035306748768552093579331643900572773332310229064776908822710383981248546969022934089732941155905049737340623376952258904131807819178697924434130116509640138876000612723556122500401467812751174583141417844177468574492749404072837906563760499841405538134393320948111661162245317147956381693473074231030235525647003038319255723468077317479573946021112475208715150278914069199153011168005438325642695885821355718643941874920874540793304756356335607431816469821712318944407926940646457704867977587872907313420223258121640951419618841699048881973971564838348185933522768986844055936849123287957926426908690942959083744766800099511098841043443981710692221285477813931324109402491654502110432887731209408219628552442088347131640272522372102026191256770494025829068580759783586689618372049064026156650859316062601497766273706406276401180469745861638511090968066893528557310401429604189220789333935189757861155380339284378144735314194763977512455426084128239348320754373693442273388995189773274109199728597736862178666442680261649860434495317197787432052557033976852827181639614237214916554343324479482571360935597944565357360538439687876345233612862839059056101140713694194633188390479630921328514394888595942871888025131749861183639179041485878910603238136354933494507564734273767927991846149243409779199902827086378037040962375959997222454942763445327203596834999976255965162599749116325390253585823590386652716383596761514306746890099652786631092415823543869221604345477143996150102039874862319723102641936682106107485623101432642025251089312721186368564748990285107592193110650997068676969132865764210351487004068486235281719857848313326729957170847678471) (instOfNatNat (nat_lit 59846291084800399521907899281054102134762674653616674038172039166840491689668250304045640858364256600184439824224553612554207856108154844673540297557541769570317713300647810499244639180203053883928562897458166588239762415306303029722677983715206454486655432334513826079287080214826232193340873482816656005050572404317108458916208611521853394078448569088348368863902202579174800478078042868547418428969158024433358325952840267949540992269852178504561493887290949616682098910218413491825258927706888442204993008195063687587195941565869058232890925195596556712737663759995905098719593066413616627249151865688323938569656017668738585527858574502806802928745439601956771006867376099002820040274579675444768971292998316955336962651765401553193383005381959164955190039434158377910502250308164905136062482199871898662275895805627061922216241827146647431913014742447347999889686584272412890318590306112405428835886374041017258892144297628052157042995784787084443791630717189669533311675813212061821838638985801741504803272964185793457210192554437016492254212936741304856434234930937263035306748768552093579331643900572773332310229064776908822710383981248546969022934089732941155905049737340623376952258904131807819178697924434130116509640138876000612723556122500401467812751174583141417844177468574492749404072837906563760499841405538134393320948111661162245317147956381693473074231030235525647003038319255723468077317479573946021112475208715150278914069199153011168005438325642695885821355718643941874920874540793304756356335607431816469821712318944407926940646457704867977587872907313420223258121640951419618841699048881973971564838348185933522768986844055936849123287957926426908690942959083744766800099511098841043443981710692221285477813931324109402491654502110432887731209408219628552442088347131640272522372102026191256770494025829068580759783586689618372049064026156650859316062601497766273706406276401180469745861638511090968066893528557310401429604189220789333935189757861155380339284378144735314194763977512455426084128239348320754373693442273388995189773274109199728597736862178666442680261649860434495317197787432052557033976852827181639614237214916554343324479482571360935597944565357360538439687876345233612862839059056101140713694194633188390479630921328514394888595942871888025131749861183639179041485878910603238136354933494507564734273767927991846149243409779199902827086378037040962375959997222454942763445327203596834999976255965162599749116325390253585823590386652716383596761514306746890099652786631092415823543869221604345477143996150102039874862319723102641936682106107485623101432642025251089312721186368564748990285107592193110650997068676969132865764210351487004068486235281719857848313326729957170847678471)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece588_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece588_q852_oai
