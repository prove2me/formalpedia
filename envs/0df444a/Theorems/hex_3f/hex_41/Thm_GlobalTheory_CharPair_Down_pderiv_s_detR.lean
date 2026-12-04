-- Prove2me | Theorems.hex_3f.hex_41.Thm_GlobalTheory_CharPair_Down_pderiv_s_detR
-- name    : GlobalTheory.CharPair.Down.pderiv_s_detR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:08:17.77601+00:00
-- url     : https://prove2.me/theorems/3f417890-e795-5d6a-adaa-2261fe664a0b
-- title:
--   Down: pderiv s det R
-- statement:
--   The Down construction uses the pderiv s det R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionLowerLeftCommutesEmbedding.lean#L69-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionLowerLeftCommutesEmbedding.lean#L69-L85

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

theorem GlobalTheory.CharPair.Down.pderiv_s_detR (h : P ≤ R) (a : Fin P) (c : Fin R) :
    pderiv (Sum.inl a, Sum.inl c) (detR P Q R h) =
      ∑ j : Fin P, if Fin.castLE h j = c then (blockR (Q := Q) h).adjugate j a else 0 := by sorry
