-- Prove2me | Theorems.hex_2f.hex_19.Thm_GlobalTheory_DetInv_Twist_twist_apply
-- name    : GlobalTheory.DetInv.Twist.twist_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:31:14.771518+00:00
-- url     : https://prove2.me/theorems/2f19b69b-d28d-41e5-9586-4103db9b25b1
-- title:
--   Twist: twist apply
-- statement:
--   The Twist construction uses the twist apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrobeniusTwistedFrame.lean#L83-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrobeniusTwistedFrame.lean#L83-L84

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_75.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOfPadic
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusTwistedFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.Twist
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ]
variable {N h : ℕ}

theorem GlobalTheory.DetInv.Twist.twist_apply (e : (Fin N → RL p O Λ) ≃ₗ[Ainf p O] (Fin h → Ainf p O)) (w) :
    twist e w = fun j => phiInv p O (e (fun i => phiR (w i)) j) := by sorry
