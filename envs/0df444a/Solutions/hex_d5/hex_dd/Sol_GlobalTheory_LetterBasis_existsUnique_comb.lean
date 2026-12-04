-- Prove2me | solution 1 for GlobalTheory.LetterBasis.existsUnique_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:32:22.403327+00:00
-- url     : https://prove2.me/submissions/f0fb77e3-a380-49e4-86d1-674b4b71fdcd

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_SqrtNegDiscMemCoeffField
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralDiscrMulOfTraceInt
import Definitions.hex_8f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsPullOfIsSmulPt
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfPow
import Definitions.hex_7d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LeftEqOfIsLieCombSingle
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_15.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmLettersIsLieBasisAlongArc
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LetterBasis
namespace GlobalTheory.LetterBasis
theorem _root_.solution {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} {u u' : Fin n → V}
    (hu : LinearIndependent K u) (h : ∀ k, ∃ cf : Fin n → K, u k = ∑ j, cf j • u' j) {w : V}
    (hw : ∃ cf : Fin n → K, w = ∑ j, cf j • u' j) : ∃! cf : Fin n → K, w = ∑ k, cf k • u k := by
  have mem : ∀ {x : V} {u : Fin n → V}, x ∈ Submodule.span K (Set.range u) ↔ ∃ cf : Fin n → K, x = ∑ j, cf j • u j :=
    fun {x u} => (Submodule.mem_span_range_iff_exists_fun K).trans (exists_congr fun _ => eq_comm)
  have := FiniteDimensional.span_of_finite K (Set.finite_range u')
  have e : Submodule.span K (Set.range u) = Submodule.span K (Set.range u') :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => mem.2 (h k)))
      ((finrank_range_le_card u').trans (finrank_span_eq_card hu).ge)
  obtain ⟨cf, hcf⟩ := mem.1 (e ▸ mem.2 hw)
  exact ⟨cf, hcf, fun cf' h' => funext (Fintype.linearIndependent_iffₛ.1 hu _ _ (h'.symm.trans hcf))⟩
end GlobalTheory.LetterBasis
