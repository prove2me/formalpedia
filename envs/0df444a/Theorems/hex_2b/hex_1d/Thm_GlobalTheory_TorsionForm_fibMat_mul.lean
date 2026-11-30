-- Prove2me | Theorems.hex_2b.hex_1d.Thm_GlobalTheory_TorsionForm_fibMat_mul
-- name    : GlobalTheory.TorsionForm.fibMat_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:51:10.751448+00:00
-- url     : https://prove2.me/theorems/2b1d92cb-81ee-5d06-b9ba-66cec4065dc6
-- title:
--   Torsion Form: fib Mat mul
-- statement:
--   The Torsion Form construction uses the fib Mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapApply.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapApply.lean#L29-L31

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm

theorem GlobalTheory.TorsionForm.fibMat_mul (n : ℕ) {g : ℕ} (a a' : Matrix (Fin g) (Fin g) ℂ) :
    fibMat n a * fibMat n a' = fibMat n (a * a') := by sorry
