-- Prove2me | solution 1 for GlobalTheory.Grow.unifModGrowth_of_isUnifModerate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:13:48.756133+00:00
-- url     : https://prove2.me/submissions/13df936a-36d1-45e0-abb7-89f3451b7d50

import Mathlib
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFinNormComparison
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c1.hex_4c.Thm_GlobalTheory_Grow_height_comparison
import Theorems.hex_45.hex_f9.Thm_GlobalTheory_SmoothForms_exists_sigma_list
import Theorems.hex_73.hex_20.Thm_GlobalTheory_SmoothForms_foldr_Rder_eq
import Theorems.hex_35.hex_ab.Thm_GlobalTheory_T_adelicUnitary_realPoints_structure_realPlaces


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct ContDiff
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Grow
open GlobalTheory.SmoothForms
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies (IsUnifModerate IsSmoothInf)
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
namespace GlobalTheory.Grow
theorem _root_.solution (hθ : IsInfFam θ) {φ : GA D V → ℂ}
    (h : IsUnifModerate θ V (expInf θ V) φ) : UnifModGrowth V θ φ := by
  obtain ⟨K, hK, hh⟩ := height_comparison V hθ
  obtain ⟨A, hA⟩ := h
  have key : ∀ ψ : GA D V → ℂ, (∃ C : ℝ, ∀ g, ‖ψ g‖ ≤ C * (GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.height θ V g : ℝ) ^ A) →
      ModGrowthExp V A ψ := by
    rintro ψ ⟨C, hC⟩
    refine ⟨|C| * K ^ A, fun g => (hC g).trans ?_⟩
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (NNReal.coe_nonneg _) (hh g).1 A)
      (pow_nonneg (NNReal.coe_nonneg _) A) (abs_nonneg _)
  refine ⟨A, fun l hl => key _ ?_⟩
  obtain ⟨l', hl'⟩ := exists_sigma_list l hl
  rw [hl', foldr_Rder_eq ((GlobalTheory.T.adelicUnitary_realPoints_structure_realPlaces D).2 θ hθ V)]
  exact hA _
end GlobalTheory.Grow
