-- Prove2me | Theorems.hex_1a.hex_9a.Thm_GlobalTheory_AdelicU_htOf_eq_one
-- name    : GlobalTheory.AdelicU.htOf_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:33:58.167085+00:00
-- url     : https://prove2.me/theorems/1a9acd0a-0f05-5c15-83cd-dac34fb07419
-- title:
--   Adelic U: ht Of eq one
-- statement:
--   The Adelic U construction uses the ht Of eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean#L31-L33

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.AdelicU.htOf_eq_one {N : Matrix n n A → ℝ≥0} {g : GL n A} :
    htOf N g = 1 ↔ N (g : Matrix n n A) ≤ 1 ∧ N ((g⁻¹ : GL n A) : Matrix n n A) ≤ 1 := by sorry
