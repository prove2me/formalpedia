-- Prove2me | solution 1 for GlobalTheory.RealPlaceCompare.quotFormula_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:35:04.105222+00:00
-- url     : https://prove2.me/submissions/3130cd1d-fbb5-476f-9289-cbcb9b8ed8eb

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExpStatement
import Definitions.hex_62.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPointStatement
import Definitions.hex_1b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadricStatement
import Definitions.hex_3c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversionHaarSymmFormStatement
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Theorems.hex_95.hex_47.Thm_GlobalTheory_RealPlaceCompare_qf_eq
import Theorems.hex_22.hex_c9.Thm_GlobalTheory_RealPlaceCompare_isPerpFrame_iff
import Theorems.hex_e1.hex_92.Thm_GlobalTheory_RealPlaceCompare_isPerpEmb_iff
import Theorems.hex_40.hex_09.Thm_GlobalTheory_RealPlaceCompare_exists_isDxDq
import Theorems.hex_4b.hex_e8.Thm_GlobalTheory_RealPlaceCompare_isDxDq_local
import Theorems.hex_54.hex_14.Thm_GlobalTheory_RealPlaceCompare_fib_eq
import Theorems.hex_5a.hex_8e.Thm_GlobalTheory_RealPlaceCompare_ae_qf
import Theorems.hex_b0.hex_7f.Thm_GlobalTheory_RealPlaceCompare_formula_iff
import Theorems.hex_bd.hex_2b.Thm_GlobalTheory_T_exists_borelSection_unitary_orbit_quadric


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealPlaceCompare
open MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.RealPlaceCompare
theorem _root_.solution (c : CDHaar) (P Q P' Q' : ℕ) {β : ℝ} (hβ : β ≠ 0) :
    PerpendicularEmbedding.QuotFormula c P Q P' Q' β ↔
      ∀ x₀ : ActionCoordinates.Wsp P Q, ActionCoordinates.qf x₀ = β → PointClauses c P Q P' Q' β x₀ := by
  unfold PointClauses
  rw [qf_eq]
  refine forall_congr' fun x₀ => forall_congr' fun h0 => ?_
  constructor
  · rintro ⟨⟨⟨A, j⟩, hA⟩, H⟩
    refine ⟨fun y hy => ?_, ⟨_, j, (isPerpFrame_iff x₀ A j).2 hA⟩, fun A' ι hι => ?_⟩
    · obtain ⟨-, ⟨fib, hfib⟩, H2⟩ := H _ hA
      obtain ⟨⟨s, hs⟩, -⟩ := H2 fib hfib
      exact ⟨(s y)⁻¹, by rw [inv_inv]; exact hs.2 y hy⟩
    · have hι' := (isPerpEmb_iff x₀ A' ι).2 hι
      obtain ⟨hr, ⟨fib, hfib⟩, H2⟩ := H (_, ι) hι'
      obtain ⟨⟨s, hs⟩, H3⟩ := H2 fib hfib
      refine ⟨hr, fun fib' hfib' t ht => ?_⟩
      rw [fib_eq hβ hfib hfib']
      exact (formula_iff c hβ h0 hι' hr _ (ae_qf hfib β) _ hs.2 ht).1 (H3 s hs)
  · rintro ⟨-, ⟨A, j, hA⟩, H⟩
    refine ⟨⟨(_, j), (isPerpEmb_iff x₀ A j).2 hA⟩, ?_⟩
    rintro ⟨A', ι⟩ hι
    obtain ⟨hr, H2⟩ := H _ ι ((isPerpFrame_iff x₀ A' ι).2 hι)
    refine ⟨hr, exists_isDxDq P Q, fun fib hfib => ⟨GlobalTheory.T.exists_borelSection_unitary_orbit_quadric P Q β x₀ hβ h0, fun s hs => ?_⟩⟩
    have ht : ∀ y, PerpendicularEmbedding.qf y = β → PerpendicularEmbedding.act ((s y)⁻¹)⁻¹ x₀ = y := fun y hy => by
      rw [inv_inv]; exact hs.2 y hy
    exact (formula_iff c hβ h0 hι hr _ (ae_qf hfib β) _ hs.2 ht).2
      (H2 fib (isDxDq_local hfib β) _ ht)
end GlobalTheory.RealPlaceCompare
