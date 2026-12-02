-- Prove2me | Theorems.hex_3f.hex_1a.Thm_UnitaryProducts_norm_sub_le_integral_sub_off_countable
-- name    : UnitaryProducts.norm_sub_le_integral_sub_off_countable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:09:04.113196+00:00
-- url     : https://prove2.me/theorems/3f1a1d8f-d168-5781-b05d-5ccf40298c1b
-- title:
--   Unitary Products: norm sub le integral sub off countable
-- statement:
--   Duhamel's estimate (2.3), the core of `duhamel` (equation (2.3)): unitary curves $U$, $V$
--   with $U(a) = V(a)$ that solve $iU' = HU$ and $iV' = GV$ outside a countable set satisfy
--   $\|U(b) - V(b)\| \le \int_a^b \|H - G\|$. Hermiticity follows from the unitary solution
--   when differentiating $U^\dagger$; the integrability of $\|H - G\|$ is a hypothesis.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/DuhamelIntegral.lean#L68-L106
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/DuhamelIntegral.lean#L68-L106

module
public import Definitions.hex_5d.hex_23.Def_UnitaryProducts_Evolution_DysonSeries
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_sub_le_integral_sub_off_countable {H G U V : ℝ → 𝕄} {a b : ℝ}
    (S : Set ℝ) (hS : S.Countable) (hab : a ≤ b)
    (hUc : ContinuousOn U (Icc a b)) (hVc : ContinuousOn V (Icc a b))
    (hU : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt U (-I • (H t * U t)) (Icc a b) t)
    (hV : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt V (-I • (G t * V t)) (Icc a b) t)
    (hUU : ∀ t ∈ Icc a b, star (U t) * U t = 1)
    (hVV : ∀ t ∈ Icc a b, star (V t) * V t = 1)
    (hUV : U a = V a)
    (hi : IntervalIntegrable (fun t ↦ ‖H t - G t‖) volume a b) :
    ‖U b - V b‖ ≤ ∫ t in a..b, ‖H t - G t‖ := by sorry
