-- Prove2me | Theorems.hex_15.hex_20.Thm_GlobalTheory_SimNormal_diagonal_comm_of_comm
-- name    : GlobalTheory.SimNormal.diagonal_comm_of_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:53:48.280814+00:00
-- url     : https://prove2.me/theorems/1520497b-8425-5a77-b918-c286c88bfbb5
-- title:
--   Sim Normal: diagonal comm of comm
-- statement:
--   The Sim Normal construction uses the diagonal comm of comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianPosDefSimultaneousNormalForm.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianPosDefSimultaneousNormalForm.lean#L8-L17

import Mathlib
import Definitions.hex_5b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOfSkewHermitianTwist
import Definitions.hex_b9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianPosDefSimultaneousNormalForm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.SimNormal

theorem GlobalTheory.SimNormal.diagonal_comm_of_comm {n : ℕ} {d f : Fin n → ℂ} {g : Matrix (Fin n) (Fin n) ℂ}
    (h : diagonal d * g = g * diagonal d) (hf : ∀ i j, d i = d j → f i = f j) :
    diagonal f * g = g * diagonal f := by sorry
