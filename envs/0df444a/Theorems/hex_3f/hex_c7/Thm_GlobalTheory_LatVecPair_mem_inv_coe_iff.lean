-- Prove2me | Theorems.hex_3f.hex_c7.Thm_GlobalTheory_LatVecPair_mem_inv_coe_iff
-- name    : GlobalTheory.LatVecPair.mem_inv_coe_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T10:43:54.040259+00:00
-- url     : https://prove2.me/theorems/3fc7700e-07e1-5713-8850-b32232d092bf
-- title:
--   Lat Vec Pair: mem inv coe iff
-- statement:
--   The Lat Vec Pair construction uses the mem inv coe iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeNonzeroVectorPairNormalForms.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeNonzeroVectorPairNormalForms.lean#L11-L22

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatVecPair
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.LatVecPair.mem_inv_coe_iff {𝔞 : Ideal (𝓞 E)} (h : 𝔞 ≠ ⊥) (c : E) :
    c ∈ ((𝔞 : FractionalIdeal (𝓞 E)⁰ E))⁻¹ ↔ ∀ t ∈ 𝔞, (t : E) * c ∈ (algebraMap (𝓞 E) E).range := by sorry
