-- Prove2me | solution 1 for UnitaryProducts.Prose.eigenvalues_mem_open_turn_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:37:14.718203+00:00
-- url     : https://prove2.me/submissions/83eb27b4-9662-4f78-b297-c951039cd90d

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks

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
theorem _root_.solution {H : 𝕄} (hH : H.IsHermitian) {α : ℝ}
    (hn : ‖H - ((α + π : ℝ) : ℂ) • 1‖ < π) :
    ∀ i, hH.eigenvalues i ∈ Ioo α (α + 2 * π) := by
  intro i
  have hm : (hH.eigenvalues i : ℂ) ∈ spectrum ℂ H := by
    rw [hH.spectrum_eq_image_range]
    exact ⟨hH.eigenvalues i, ⟨i, rfl⟩, rfl⟩
  have hmem : (hH.eigenvalues i : ℂ) - ((α + π : ℝ) : ℂ) ∈
      spectrum ℂ (H - algebraMap ℂ 𝕄 ((α + π : ℝ) : ℂ)) := by
    rw [← spectrum.sub_singleton_eq]
    exact Set.sub_mem_sub hm rfl
  have hb := spectrum.norm_le_norm_of_mem hmem
  rw [Algebra.algebraMap_eq_smul_one] at hb
  have he : ‖(hH.eigenvalues i : ℂ) - ((α + π : ℝ) : ℂ)‖ =
      |hH.eigenvalues i - (α + π)| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [he] at hb
  have hh := abs_lt.mp (hb.trans_lt hn)
  constructor <;> linarith [hh.1, hh.2]
end UnitaryProducts.Prose
