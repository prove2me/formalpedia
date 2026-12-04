-- Prove2me | Theorems.hex_11.hex_22.Thm_GlobalTheory_FlagBase_OneClass_pi_compl
-- name    : GlobalTheory.FlagBase.OneClass.pi_compl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:56:01.707095+00:00
-- url     : https://prove2.me/theorems/1122b482-bcce-5f35-b2be-8092e8d2532e
-- title:
--   One Class: pi compl
-- statement:
--   The One Class construction uses the pi compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagClassMeasureBoundLatticeStabiliser.lean#L165-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagClassMeasureBoundLatticeStabiliser.lean#L165-L172

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsSatFlagOne
import Definitions.hex_58.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryIwasawaIntegrationFormulaRealPlaceStatement
import Definitions.hex_8a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalIntegralPointsCovolumeStatement
import Definitions.hex_ba.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsSaturatedIsotropicFlagOfAdaptedBasisStatement
import Definitions.hex_5e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTotallyIsotropicFlagComplexifiedSaturatedFlagStatement
import Definitions.hex_04.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGaugeMeasuresIsotropicFlagParabolicStatement
import Definitions.hex_5a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutInstDegreeRootDiscriminantRankStatement
import Definitions.hex_21.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlagStatement
import Definitions.hex_ec.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorIntegralModIntegralPointsLeStatement
import Definitions.hex_4c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GradedPieceSizesUnipotentLeviCompactMoveStatement
import Definitions.hex_2b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableCosetSectionStatement
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetIwasawaSliceOfTransversalStatement
import Definitions.hex_19.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaSliceIndicatorLintegralLeStatement
import Definitions.hex_bf.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaNMKIntegrationPiProductStatement
import Definitions.hex_58.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableFlagLocalSizesUnitaryStatement
import Definitions.hex_ac.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitaryStatement
import Definitions.hex_3e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeepsStatement
import Definitions.hex_13.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroupsStatement
import Definitions.hex_53.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGradedPieceSizesStabiliserMulStatement
import Definitions.hex_39.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLatticeStabiliserRealGroupMulMemStatement
import Definitions.hex_5f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLayerProductMeasureMulProdLocalStatement
import Definitions.hex_00.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagClassMeasureBoundLatticeStabiliser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.OneClass

theorem GlobalTheory.FlagBase.OneClass.pi_compl {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, MeasurableSpace (G i)]
    (μ : ∀ i, Measure (G i)) [∀ i, SigmaFinite (μ i)] (H : ∀ i, Subgroup (G i))
    (h : ∀ i, μ i (H i : Set (G i))ᶜ = 0) :
    Measure.pi μ (Subgroup.pi Set.univ H : Set (∀ i, G i))ᶜ = 0 := by sorry
