-- Prove2me | Theorems.hex_14.hex_cb.Thm_GlobalTheory_ThK_UnipDom_CoSkew_fA_sum_left
-- name    : GlobalTheory.ThK.UnipDom.CoSkew.fA_sum_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:41:32.64474+00:00
-- url     : https://prove2.me/theorems/14cb8787-e898-5d66-b610-58e8151b9af8
-- title:
--   Co Skew: f A sum left
-- statement:
--   The Co Skew construction uses the f A sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCentralCoordinateDetermined.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCentralCoordinateDetermined.lean#L50-L53

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_0f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCentralCoordinateDetermined
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.CoSkew
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.ThK.UnipDom.CoSkew.fA_sum_left {ι : Type} (s : Finset ι) (f : ι → Fin n → AE F E) (w : Fin n → AE F E) :
    fA σ J (∑ j ∈ s, f j) w = ∑ j ∈ s, fA σ J (f j) w := by sorry
