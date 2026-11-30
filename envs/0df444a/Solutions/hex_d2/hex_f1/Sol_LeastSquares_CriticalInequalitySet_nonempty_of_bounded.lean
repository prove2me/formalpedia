-- Prove2me | solution 1 for LeastSquares.CriticalInequalitySet_nonempty_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:20:30.403576+00:00
-- url     : https://prove2.me/submissions/a43ec35b-8b5c-4019-a11d-df8ba0ec43f5

import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Theorems.hex_d5.hex_bf.Thm_LeastSquares_critical_radius_exists_of_complexity_bound

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {H : Set (X → ℝ)} {x : Fin n → X}
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ δ : ℝ, 0 < δ → LocalGaussianComplexity n H δ x ≤ M) :
    (CriticalInequalitySet n σ H x).Nonempty := by
  obtain ⟨δ, hδ_pos, hδ_CI⟩ := critical_radius_exists_of_complexity_bound hσ hM hbound
  exact ⟨δ, hδ_pos, hδ_CI⟩
end LeastSquares
