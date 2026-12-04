-- Prove2me | Theorems.hex_2e.hex_2f.Thm_GlobalTheory_GKFactor_weylRep_mul_inv_diag
-- name    : GlobalTheory.GKFactor.weylRep_mul_inv_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:24:05.215652+00:00
-- url     : https://prove2.me/theorems/2e2f291f-2df2-540a-b038-7fc72ead5ae1
-- title:
--   GKFactor: weyl Rep mul inv diag
-- statement:
--   The GKFactor construction uses the weyl Rep mul inv diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylRepInvMulDiag.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylRepInvMulDiag.lean#L18-L23

import Mathlib
import Definitions.hex_40.hex_ac.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GindikinKarpelevich_b751f5ace510dcb8
import Definitions.hex_e7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylRepInvMulDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.WeylCell
open GlobalTheory GlobalTheory.GKFactor
variable {k : Type} [Field k] {n : ℕ}
local notation "M" x:max => ((x : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)

theorem GlobalTheory.GKFactor.weylRep_mul_inv_diag {w : Equiv.Perm (Fin n)} {x : GL (Fin n) k} (hx : IsWeylRep w x) (p : Fin n) :
    (M x) (w p) p * (M x⁻¹) p (w p) = 1 := by sorry
