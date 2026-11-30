-- Prove2me | Theorems.hex_30.hex_13.Thm_WatsonPseudodeterminism_MASeparation_LB_core_lower_bound
-- name    : WatsonPseudodeterminism.MASeparation.LB.core_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:37.330189+00:00
-- url     : https://prove2.me/theorems/30133121-793f-5a50-a6bb-7a615b00d93c
-- title:
--   Combinatorial core of the N·BPP lower bound
-- statement:
--   Let $n=r^2$ with $r\ge10^4$ even and $24\le d\le r/100$. There is no total function $F'$ on the inputs of $F_n=f_n\circ g^n$ that (i) is $0$ on every $0$-input of $F_n$, (ii) is $1$ on at least a $2^{-d}$ fraction of the slice $S^n_z$ for $z=1^{n/2}0^{n/2}$, (iii) admits good approximating protocols of depth $d$ with error $0.01$ on valid inputs and (iv) admits good approximating protocols of depth $2d^2$ with error $0.01\cdot2^{-d}$ on valid inputs.
-- source:
--   Watson, Pseudodeterminism and MA != NP^BPP in Communication Complexity, STOC 2027 submission #13, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/13.pdf, §4 (pp. 10-14), proof of F ∉ NP^BPP

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

namespace WatsonPseudodeterminism.MASeparation.LB

open WatsonPseudodeterminism.MASeparation

/-- Combinatorial core of the N·BPP lower bound of §4 (n = r², d ≤ √n/100). -/
theorem core_lower_bound (r d : ℕ) (hr : 10 ^ 4 ≤ r) (hreven : Even r) (hd1 : 24 ≤ d) (hd2 : (d : ℝ) ≤ r / 100)
    (F' : BlockInput (gadgetLength (r * r)) (r * r) → BlockInput (gadgetLength (r * r)) (r * r) → Bool)
    (hsound : ∀ x y, liftedFn (r * r) x y = some false → F' x y = false)
    (hdense : (2 : ℝ) ^ (-(d : ℝ)) *
        ((slice (fullRectangle (gadgetLength (r * r)) (r * r)) (zeroOne (r * r))).card : ℝ) ≤
      (((slice (fullRectangle (gadgetLength (r * r)) (r * r)) (zeroOne (r * r))).filter
        (fun p => F' p.1 p.2 = true)).card : ℝ))
    (hA : GoodApprox d F' (ValidSet (r * r)) 0.01)
    (hB : GoodApprox (2 * d ^ 2) F' (ValidSet (r * r)) (0.01 * (2 : ℝ) ^ (-(d : ℝ)))) :
    False := by sorry

end WatsonPseudodeterminism.MASeparation.LB
