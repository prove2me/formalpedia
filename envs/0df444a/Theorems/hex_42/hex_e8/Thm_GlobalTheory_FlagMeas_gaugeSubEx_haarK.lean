-- Prove2me | Theorems.hex_42.hex_e8.Thm_GlobalTheory_FlagMeas_gaugeSubEx_haarK
-- name    : GlobalTheory.FlagMeas.gaugeSubEx_haarK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:03:48.99813+00:00
-- url     : https://prove2.me/theorems/42e8e024-8d54-5aa5-ab16-084032ac89f8
-- title:
--   Flag Meas: gauge Sub Ex haar K
-- statement:
--   The Flag Meas construction uses the gauge Sub Ex haar K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGaugeMeasuresIsotropicFlagParabolic.lean#L27-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGaugeMeasuresIsotropicFlagParabolic.lean#L27-L50

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_9c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRiemannianHaarUnitaryJSubgroupOfAlgebraStatement
import Definitions.hex_b5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadiStatement
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebraIsotropicFlagSelfAdjointLeviStatement
import Definitions.hex_de.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGaugeMeasuresIsotropicFlagParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.FlagMeas

theorem GlobalTheory.FlagMeas.gaugeSubEx_haarK (n : ℕ) (ε : Fin n → Bool) :
    ∃ μ : Measure (Formalism.REAL.UJ ε), μ (maxK ε)ᶜ = 0 ∧ μ Set.univ = 1 ∧
      ∀ k ∈ maxK ε, μ.map (fun g => k * g) = μ := by sorry
