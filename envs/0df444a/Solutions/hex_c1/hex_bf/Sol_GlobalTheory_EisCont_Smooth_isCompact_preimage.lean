-- Prove2me | solution 1 for GlobalTheory.EisCont.Smooth.isCompact_preimage
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:18:29.588933+00:00
-- url     : https://prove2.me/submissions/c021a7be-cb46-4812-9d22-c3790c547818

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_22.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyOnto
import Definitions.hex_78.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedKFiniteFiniteDimensional
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_2e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionSmooth
import Theorems.hex_a8.hex_bb.Thm_GlobalTheory_EisCont_Smooth_isOpenEmbedding_val
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_SmoothFactor_isClosedEmbedding_toHomUnits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Set Filter GlobalTheory.Doubling GlobalTheory.EisCont
open CompanionTheory.D.gk.admitted.Gard (contDiff_integral_comp contDiff_Phi isCompact_mul_inv integral_mul_right_of_conj)
open scoped ContDiff NNReal
open GlobalTheory GlobalTheory.EisCont GlobalTheory.EisCont.Smooth
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] {N : ℕ}
  (j : H →* G) (ι : H →* Matrix (Fin N) (Fin N) ℂ)
variable {j ι} {φ : G → ℂ}
variable [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
theorem solution (hι : IsEmbedding ι) (h1 : ∀ y, ‖(ι y).det‖ = 1) {T : Set (Matrix (Fin N) (Fin N) ℂ)}
    (hT : IsCompact T) : IsCompact (ι ⁻¹' T) := by
  have h2 : IsCompact (Units.val ⁻¹' (T ∩ {B | ‖B.det‖ = 1})) := (isOpenEmbedding_val N).isInducing.isCompact_preimage'
    (hT.inter_right (isClosed_eq continuous_id.matrix_det.norm continuous_const)) fun B hB =>
      (Matrix.isUnit_iff_isUnit_det B).2 (IsUnit.mk0 _ fun e => by simpa [e] using hB.2)
  convert (GlobalTheory.SmoothFactor.isClosedEmbedding_toHomUnits (ι := ι) hι).isCompact_preimage h2 using 1
  exact Set.ext fun y => (and_iff_left (h1 y)).symm
