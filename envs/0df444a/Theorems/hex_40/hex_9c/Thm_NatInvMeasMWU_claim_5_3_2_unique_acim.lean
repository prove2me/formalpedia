-- Prove2me | Theorems.hex_40.hex_9c.Thm_NatInvMeasMWU_claim_5_3_2_unique_acim
-- name    : NatInvMeasMWU.claim_5_3_2_unique_acim
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:13.067432+00:00
-- url     : https://prove2.me/theorems/409c7a59-422a-5cc0-9468-d0d287a99d0e
-- title:
--   Section 5.3.2 claim (case 1.b.i) — parameters in [27.5, 40] × [0.25, 0.5] with F²(y_r) = y_l and F³(y_l) = y_f exist, and for them f_MW has a unique acim and no attracting periodic orbit
-- statement:
--   (1) There are $a\in[27.5,40]$ and $b\in[0.25,0.5]$ such that the conjugate map $F(y)=y+b-1/(e^{-ay}+1)$ satisfies $F^2(y_r)=y_l$ and $F^3(y_l)=y_f$, where $y_l,y_r$ are the left and right critical points of $F$ and $y_f$ its fixed point. (2) For every such pair $(a,b)$ the MWU map $f_{MW}$ on $[0,1]$ has an absolutely continuous invariant probability measure, it is the only one, and $f_{MW}$ has no attracting periodic orbit.
--
--   Differences from the source:
--   - generalization: "find at least one value of parameters a, b for which … there is a unique absolutely continuous invariant measure and no attracting periodic orbits", located in the rectangle through F²(y_r) = y_l and F³(y_l) = y_f → existence of (a, b) in the rectangle satisfying both equations, and for every (a, b) in the rectangle satisfying them, existence and uniqueness of the acim and no attracting periodic orbit; reason: the paper derives the conclusion from the two equations alone (by [38] and the support argument on p. 11); the existential source claim is the special case
--   - reading: y_l, y_r, y_f: the left and right critical points and the fixed point of F → y_l, y_r = (1/a) ln(c/(1 − c)) at c = c_l, c_r = 1/2 ∓ √(1/4 − 1/a), and y_f = (1/a) ln(b/(1 − b)); reason: the conjugacy y = (1/a) ln(x/(1 − x)) of p. 8 carries the critical points c_l, c_r and the fixed point b of f_MW to those of F
--   - reading: unique absolutely continuous invariant measure → ∃! Borel probability measure on [0,1] that is f_MW-invariant and absolutely continuous w.r.t. Lebesgue measure; reason: p. 10: measures are probability measures and absolutely continuous means w.r.t. Lebesgue
--   - reading: no attracting periodic orbits → no point z and period p > 0 with z an attracting fixed point of f_MW^p on [0,1] (Section 2); reason: Section 2 definition
--   - encoding: Borel measures on [0,1] and Lebesgue measure on [0,1] → measures on the subtype unitInterval = Icc 0 1, with volume the restricted Lebesgue measure; reason: same σ-algebra and same measures; f_MW is the restriction fMWI of the real formula, which maps [0,1] into itself
-- source:
--   arXiv:2607.21805v1, Section 5.3.2, pp. 11–13 (PDF 12–14)

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
import Definitions.hex_b3.hex_9d.Def_NatInvMeasMWU_Interval
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open MeasureTheory

namespace NatInvMeasMWU

/-- **Section 5.3.2 claim, case 1.b.i** (arXiv:2607.21805v1, pp. 11–13 (PDF 12–14)).
1. There are parameters `(a, b)` in the rectangle `[27.5, 40] × [0.25, 0.5]` for which the
   conjugate MWU map `F(y) = y + b − 1/(e^{−ay} + 1)` satisfies `F²(y_r) = y_l` and
   `F³(y_l) = y_f` (second image of the right critical point is the left critical point; third
   image of the left critical point is the fixed point).
2. For every such pair `(a, b)` the MWU map `f_MW` on `[0,1]` has an absolutely continuous
   invariant probability measure, this measure is unique, and `f_MW` has no attracting periodic
   orbit. -/
theorem claim_5_3_2_unique_acim :
    (∃ a b : ℝ, 55 / 2 ≤ a ∧ a ≤ 40 ∧ 1 / 4 ≤ b ∧ b ≤ 1 / 2 ∧
      (Fconj a b)^[2] (yr a) = yl a ∧ (Fconj a b)^[3] (yl a) = yf a b) ∧
    ∀ a b : ℝ, 55 / 2 ≤ a → a ≤ 40 → 1 / 4 ≤ b → b ≤ 1 / 2 →
      (Fconj a b)^[2] (yr a) = yl a → (Fconj a b)^[3] (yl a) = yf a b →
      (∃! μ : Measure unitInterval, IsACIP (fMWI a b) μ) ∧
      ¬ ∃ p : ℕ, ∃ z : unitInterval, IsAttractingPeriodicPt (fMWI a b) p z := by sorry

end NatInvMeasMWU
