-- Prove2me | Theorems.hex_31.hex_ae.Thm_GlobalTheory_DegCnt_MidLayer_relIndex_prodGrp_le
-- name    : GlobalTheory.DegCnt.MidLayer.relIndex_prodGrp_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:46:13.536382+00:00
-- url     : https://prove2.me/theorems/31ae35b1-7023-5a44-9363-08795b3e1871
-- title:
--   Mid Layer: rel Index prod Grp le
-- statement:
--   The Mid Layer construction uses the rel Index prod Grp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarInvVolumeMiddleLayerEichlerLe.lean#L378-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarInvVolumeMiddleLayerEichlerLe.lean#L378-L446

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolEqInfMulSupAndMono
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormTerminalDeterminantStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_62.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnramStatement
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeMiddleLayerEichlerLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.MidLayer
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem GlobalTheory.DegCnt.MidLayer.relIndex_prodGrp_le [FiniteDimensional K V] {k : ℕ} {W : Submodule K V}
    (hW : Module.finrank K W ≤ k) {A : Submodule (𝓞 K) K} (hA : A.FG) {C : AddSubgroup K}
    (hC : C ≤ A.toAddSubgroup) (hCA : C.relIndex A.toAddSubgroup ≠ 0) {L M : Submodule (𝓞 K) V}
    (hM : M.FG) (hMW : ∀ x ∈ M, x ∈ W) (hML : M ≤ L)
    (hi : M.toAddSubgroup.relIndex L.toAddSubgroup ≠ 0) :
    (prodGrp C M.toAddSubgroup).relIndex (prodGrp A.toAddSubgroup L.toAddSubgroup) ≠ 0 ∧
    (prodGrp C M.toAddSubgroup).relIndex (prodGrp A.toAddSubgroup L.toAddSubgroup) ≤
      C.relIndex A.toAddSubgroup ^ k * M.toAddSubgroup.relIndex L.toAddSubgroup := by sorry
