-- Prove2me | solution 1 for GlobalTheory.T.one_add_norm_pow_le_sum_linearForm_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:44:41.741303+00:00
-- url     : https://prove2.me/submissions/23b22327-bd28-4a81-a169-6ebaa19a05c4

import Mathlib
import Definitions.hex_3a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddNormPowLeSumLinearFormPow
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_31.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddNormPowLeSumLinearFormPowStatement
import Theorems.hex_f6.hex_0a.Thm_GlobalTheory_ArchDecay_onePlusNormPow_le_sum_linearForm_pow
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
open GlobalTheory.ArchDecay
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (N : ℕ), ∃ (K : ℕ) (l : Fin K → (κ → mixedEmbedding.mixedSpace F) →L[ℝ] ℝ) (C : ℝ), (∀ j, ‖l j‖ ≤ 1) ∧ ∀ y, (1 + ‖y‖) ^ N ≤ C * (1 + ∑ j, |l j y| ^ N) := by
  first | exact @GlobalTheory.ArchDecay.onePlusNormPow_le_sum_linearForm_pow | exact GlobalTheory.ArchDecay.onePlusNormPow_le_sum_linearForm_pow | (intros; apply GlobalTheory.ArchDecay.onePlusNormPow_le_sum_linearForm_pow <;> assumption)
end _root_.GlobalTheory.T
