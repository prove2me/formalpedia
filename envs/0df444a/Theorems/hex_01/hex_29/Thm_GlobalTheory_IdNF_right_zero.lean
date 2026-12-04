-- Prove2me | Theorems.hex_01.hex_29.Thm_GlobalTheory_IdNF_right_zero
-- name    : GlobalTheory.IdNF.right_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:39:58.833278+00:00
-- url     : https://prove2.me/theorems/012924ea-4108-591e-a76a-a747707d9d6f
-- title:
--   Id NF: right zero
-- statement:
--   The Id NF construction uses the right zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedFrameSelfNormalFormExistsProof.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedFrameSelfNormalFormExistsProof.lean#L21-L26

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_51.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFrameSelfNormalFormExistsProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions
open GlobalTheory GlobalTheory.IdNF
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem GlobalTheory.IdNF.right_zero {s : Set S.V} {y : S.V} (h : ∀ x ∈ s, S.hT y x = 0) :
    ∀ x ∈ Submodule.span E s, S.hT y x = 0 := by sorry
