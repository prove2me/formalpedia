-- Prove2me | Theorems.hex_19.hex_43.Thm_GlobalTheory_PerpSort_form_self
-- name    : GlobalTheory.PerpSort.form_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:26:16.321254+00:00
-- url     : https://prove2.me/theorems/1943f3d4-0a81-4ff4-816e-a6cddd134e57
-- title:
--   Perp Sort: form self
-- statement:
--   The Perp Sort construction uses the form self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockPerpEmbeddingOfDiagonalFrame.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockPerpEmbeddingOfDiagonalFrame.lean#L23-L32

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_6d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CdScaleIsTrueScale
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_b9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousGaussSp
import Definitions.hex_dd.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockPerpEmbeddingOfDiagonalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot GlobalTheory.GaugeQuot GlobalTheory.Mem.Vol.Scale
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.PerpSort

theorem GlobalTheory.PerpSort.form_self {n : ℕ} (ε : Fin n → Bool) (x : Fin n → ℂ) :
    star x ⬝ᵥ (Formalism.REAL.Jm ε *ᵥ x) = (GlobalTheory.GaussMean.qEps ε x : ℂ) := by sorry
