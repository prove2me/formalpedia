-- Prove2me | Theorems.hex_27.hex_7c.Thm_GlobalTheory_SliceSob_contDiff_dw
-- name    : GlobalTheory.SliceSob.contDiff_dw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:48:03.699459+00:00
-- url     : https://prove2.me/theorems/277c446c-edb5-54be-b798-be6ac6c37a16
-- title:
--   Slice Sob: cont Diff dw
-- statement:
--   The Slice Sob construction uses the cont Diff dw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SobolevPointwiseBoundWords.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SobolevPointwiseBoundWords.lean#L21-L26

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_6e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSlice
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Definitions.hex_84.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqIntervalIntegralLeMulIntervalIntegralSq
import Definitions.hex_b6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevPointwiseBoundWords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
open scoped Classical
open GlobalTheory GlobalTheory.SliceSob
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.SliceSob.contDiff_dw (l : List V) {g : V → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (dw l g) := by sorry
