-- Prove2me | solution 1 for UnitaryProducts.Prose.eq_of_evol_eq_open_turn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:38:01.546215+00:00
-- url     : https://prove2.me/submissions/d0cadcf0-794d-486a-afb2-2f14989fd674

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Theorems.hex_7a.hex_e1.Thm_UnitaryProducts_Prose_norm_center_lt_pi_of_open_turn
public import Theorems.hex_53.hex_f9.Thm_UnitaryProducts_eq_of_evol_eq
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {H K : 𝕄} (hH : H.IsHermitian) (hK : K.IsHermitian)
    {α : ℝ} (hevH : ∀ i, hH.eigenvalues i ∈ Ioo α (α + 2 * π))
    (hevK : ∀ i, hK.eigenvalues i ∈ Ioo α (α + 2 * π))
    (he : evol H 1 = evol K 1) : H = K := by
  have hnH := norm_center_lt_pi_of_open_turn hH hevH
  have hnK := norm_center_lt_pi_of_open_turn hK hevK
  apply eq_of_evol_eq (α := -(α + π))
    (r := max ‖H - ((α + π : ℝ) : ℂ) • 1‖ ‖K - ((α + π : ℝ) : ℂ) • 1‖)
    (max_lt hnH hnK) hH ?_ hK ?_ he
  · simpa only [neg_neg] using le_max_left
      ‖H - ((α + π : ℝ) : ℂ) • 1‖ ‖K - ((α + π : ℝ) : ℂ) • 1‖
  · simpa only [neg_neg] using le_max_right
      ‖H - ((α + π : ℝ) : ℂ) • 1‖ ‖K - ((α + π : ℝ) : ℂ) • 1‖
end UnitaryProducts.Prose
