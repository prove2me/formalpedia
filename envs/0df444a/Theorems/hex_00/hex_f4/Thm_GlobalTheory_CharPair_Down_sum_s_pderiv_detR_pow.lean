-- Prove2me | Theorems.hex_00.hex_f4.Thm_GlobalTheory_CharPair_Down_sum_s_pderiv_detR_pow
-- name    : GlobalTheory.CharPair.Down.sum_s_pderiv_detR_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:07:58.788292+00:00
-- url     : https://prove2.me/theorems/00f4e0b8-a184-5b8d-858b-0549c33bdc6d
-- title:
--   Down: sum s pderiv det R pow
-- statement:
--   The Down construction uses the sum s pderiv det R pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionLowerLeftCommutesEmbedding.lean#L132-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionLowerLeftCommutesEmbedding.lean#L132-L146

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_be.hex_97.Def_ReciprocityTheory_SemistableReduction_AlgebraicIndependentOfDerivations
import Definitions.hex_ce.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionLowerLeftCommutesEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
noncomputable section
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.Down
variable {P Q R : ℕ}

theorem GlobalTheory.CharPair.Down.sum_s_pderiv_detR_pow (h : P ≤ R) (k : ℕ) (a' a : Fin P) :
    ∑ c : Fin R, X (Sum.inl a', Sum.inl c) * pderiv (Sum.inl a, Sum.inl c) (detR P Q R h ^ k) =
      if a' = a then (k : Pol P Q R 0) * detR P Q R h ^ k else 0 := by sorry
