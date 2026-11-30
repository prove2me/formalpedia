-- Prove2me | Theorems.hex_3b.hex_84.Thm_GlobalTheory_PowerSumSmul_psum_smul
-- name    : GlobalTheory.PowerSumSmul.psum_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:52:16.147899+00:00
-- url     : https://prove2.me/theorems/3b84c16e-588d-5e29-a7f9-4f37f4441cfb
-- title:
--   Power Sum Smul: psum smul
-- statement:
--   The Power Sum Smul construction uses the psum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsumSmul.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsumSmul.lean#L36-L39

import Mathlib
import Definitions.hex_89.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul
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
open Finset
open GlobalTheory GlobalTheory.PowerSumSmul
variable {ι : Type} [Fintype ι] {N : ℕ}

theorem GlobalTheory.PowerSumSmul.psum_smul (r : ι → Fin N → ℝ) (c : ℝ) (τ : ι) (m : ℕ) :
    psum (fun τ i => c * r τ i) τ m = c * psum r τ m := by sorry
