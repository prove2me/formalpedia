-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.Qp_word
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:31:47.179079+00:00
-- url     : https://prove2.me/submissions/da203bf5-0f18-4dbe-bc92-3d80cab55d8d

import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
import Definitions.hex_7b.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_FrobTranslateLe
import Theorems.hex_e1.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_frob_pos
import Theorems.hex_a6.hex_9c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_n_pos
import Theorems.hex_13.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_frob_translate_le
import Theorems.hex_e2.hex_dc.Thm_Formalism_REAL_indefinite_unitary_mul_mem
import Theorems.hex_b0.hex_d2.Thm_Formalism_REAL_smooth_on_group_congr
import Theorems.hex_15.hex_4f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_coefX_Eword
import Theorems.hex_5d.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_eword_congr
import Theorems.hex_4d.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_eword_left
import Theorems.hex_0f.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_inv_mem
import Theorems.hex_4a.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_smooth_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
theorem _root_.solution {σ : Mat k r → (H →L[ℂ] H)} {D : Submodule ℂ H}
    {E : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → Module.End ℂ D}
    (hσ : IsURepOn (UJset ε) σ) (hE : IsDerivedOn ε σ D E) {x₀ : Mat k r}
    (hx₀ : Formalism.REAL.inUJ ε x₀) {ψ : Mat k r → ℂ} {v : D} {w : H}
    (hcoef : ∀ y, Formalism.REAL.inUJ ε y → coefX σ x₀ w (v : H) y = ψ (x₀⁻¹ * y))
    (hψs : Formalism.REAL.SmoothOnG ε ψ) {a : ℝ} (ha : 0 ≤ a)
    (hψd : ∀ wd, ∃ C : ℝ, ∀ y, Formalism.REAL.inUJ ε y → ‖Formalism.REAL.Eword ε wd ψ y‖ ≤ C * frob y ^ (-a))
    (wd : List (Fin (2 * r + k + 1) × Fin (2 * r + k + 1))) :
    Qp ε σ x₀ w a ((Ewd E wd v : D) : H) := by
  have e : ∀ g, Formalism.REAL.inUJ ε g → coefX σ x₀ w ((Ewd E wd v : D) : H) g =
      Formalism.REAL.Eword ε wd (fun y => ψ (x₀⁻¹ * y)) g := by
    intro g hg
    rw [← coefX_Eword hσ hE hx₀ w v wd g hg]
    exact eword_congr hcoef wd g hg
  refine ⟨Formalism.REAL.smooth_on_group_congr (Formalism.REAL.smooth_iterated_lie_derivative (smooth_left hψs (inv_mem hx₀)) wd)
    (fun g hg => (e g hg).symm), ?_⟩
  obtain ⟨C, hC⟩ := hψd wd
  refine ⟨max C 0 * frob x₀ ^ a, fun g hg => ?_⟩
  rw [e g hg, eword_left]
  have hy := Formalism.REAL.indefinite_unitary_mul_mem ε (inv_mem hx₀) hg
  have hp : 0 ≤ frob (x₀⁻¹ * g) ^ (-a) := Real.rpow_nonneg (frob_pos n_pos hy).le _
  calc ‖Formalism.REAL.Eword ε wd ψ (x₀⁻¹ * g)‖ ≤ C * frob (x₀⁻¹ * g) ^ (-a) := hC _ hy
    _ ≤ max C 0 * frob (x₀⁻¹ * g) ^ (-a) := mul_le_mul_of_nonneg_right (le_max_left _ _) hp
    _ ≤ max C 0 * (frob x₀ ^ a * frob g ^ (-a)) :=
        mul_le_mul_of_nonneg_left (frob_translate_le ha hx₀ hg) (le_max_right _ _)
    _ = max C 0 * frob x₀ ^ a * frob g ^ (-a) := by ring
end ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
