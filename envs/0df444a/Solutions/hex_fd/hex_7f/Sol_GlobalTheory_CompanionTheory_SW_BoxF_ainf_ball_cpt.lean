-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.BoxF.ainf_ball_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:03:56.756991+00:00
-- url     : https://prove2.me/submissions/518dae03-dde6-44da-8f61-7fb0496d2113

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_af.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleLocalGlobalProperties
import Definitions.hex_ef.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContDiffOnChartGlobalWhittakerCoefficient
import Definitions.hex_fe.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TotallyRealContinuousEmbeddingInfiniteAdeles
import Definitions.hex_36.hex_c6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicBoxesCompactExhaust
import Theorems.hex_1e.hex_24.Thm_GlobalTheory_CompanionTheory_SW_BoxF_ball_cpt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BoxF
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.BoxF
theorem _root_.solution (r : ℝ) : IsCompact {y : Ainf F | ∀ w, ‖y w‖ ≤ r} := by
  let S : Set (Ainf F) := Set.pi Set.univ fun w : InfinitePlace F => Metric.closedBall (0 : w.Completion) r
  have hS : IsCompact S := isCompact_univ_pi fun w => ball_cpt w r
  have e : {y : Ainf F | ∀ w, ‖y w‖ ≤ r} = S := by
    refine Set.ext fun y => ⟨fun h w _ => mem_closedBall_zero_iff.2 (h w), fun h w => ?_⟩
    exact mem_closedBall_zero_iff.1 (h w trivial)
  rw [e]
  exact hS
end GlobalTheory.CompanionTheory.SW.BoxF
