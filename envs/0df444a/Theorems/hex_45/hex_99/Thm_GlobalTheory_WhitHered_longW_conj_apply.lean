-- Prove2me | Theorems.hex_45.hex_99.Thm_GlobalTheory_WhitHered_longW_conj_apply
-- name    : GlobalTheory.WhitHered.longW_conj_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:23:30.193331+00:00
-- url     : https://prove2.me/theorems/4599c6bd-0a09-5b8e-a07d-fdfe96ca4c28
-- title:
--   Whit Hered: long W conj apply
-- statement:
--   The Whit Hered construction uses the long W conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LongWConjApply.lean#L37-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LongWConjApply.lean#L37-L53

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeviProj
import Definitions.hex_ad.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LongWConjApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open GlobalTheory GlobalTheory.WhitHered
variable {N c : ℕ} (m : Fin c → ℕ) (hN : ∑ a, m a = N)
variable (k : Type) [Field k]

theorem GlobalTheory.WhitHered.longW_conj_apply (A : GL (Fin N) k) (i j : Fin N) :
    (((longW m hN k)⁻¹ * A * longW m hN k : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j =
      (A : Matrix (Fin N) (Fin N) k) (revPlace m hN i) (revPlace m hN j) := by sorry
