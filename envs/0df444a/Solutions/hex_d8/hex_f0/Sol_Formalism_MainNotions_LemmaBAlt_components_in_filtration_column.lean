-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.components_in_filtration_column
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:53:41.534534+00:00
-- url     : https://prove2.me/submissions/a3bf8835-9b21-498d-b8cb-e7e4c7613acb

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_84.hex_68.Thm_Formalism_MainNotions_LemmaBAlt_componentsInFiltration_totalWedge
import Theorems.hex_a2.hex_18.Thm_Formalism_MainNotions_LemmaBAlt_components_in_filtration_contraction
import Theorems.hex_ba.hex_7c.Thm_Formalism_MainNotions_LemmaBAlt_right_wedge_eq_total
import Theorems.hex_e5.hex_c0.Thm_Formalism_MainNotions_LemmaBAlt_right_contraction_eq_total

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {Q : Type*} [CommRing Q] (Fl : flt_Fil Q)
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {s : ℤ} {K : Finset (Fin n) → Q} (x : Fin n → Q) (hx : ∀ m, x m ∈ Fl.F 0)
    (h : ComponentsInFiltration Fl s K) (c : ℤ) (hP hN : ℕ) : ComponentsInFiltration Fl s (colStep c hP hN x K) := by
  unfold colStep
  split_ifs
  · rw [right_wedge_eq_total]; exact componentsInFiltration_totalWedge Fl x hx h
  · rw [right_contraction_eq_total]; exact components_in_filtration_contraction Fl x hx h
  · rw [right_contraction_eq_total]; exact components_in_filtration_contraction Fl x hx h
  · rw [right_wedge_eq_total]; exact componentsInFiltration_totalWedge Fl x hx h
  · exact h
end Formalism.MainNotions.LemmaBAlt
