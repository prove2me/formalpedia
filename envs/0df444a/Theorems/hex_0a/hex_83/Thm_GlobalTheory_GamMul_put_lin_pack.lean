-- Prove2me | Theorems.hex_0a.hex_83.Thm_GlobalTheory_GamMul_put_lin_pack
-- name    : GlobalTheory.GamMul.put_lin_pack
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:48:07.040739+00:00
-- url     : https://prove2.me/theorems/0a834818-0bfb-5f25-a531-01b09325ad9d
-- title:
--   Gam Mul: put lin pack
-- statement:
--   The Gam Mul construction uses the put lin pack property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PutLinPack.lean#L7-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PutLinPack.lean#L7-L46

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PutLinPack
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul

theorem GlobalTheory.GamMul.put_lin_pack : ∀ (R : Type) [CommRing R] (n o₁ o₂ p q : ℕ), (∀ X Y : Matrix (Fin p) (Fin q) R, put n o₁ o₂ (X + Y) = put n o₁ o₂ X + put n o₁ o₂ Y) ∧ (∀ X : Matrix (Fin p) (Fin q) R, put n o₁ o₂ (-X) = -put n o₁ o₂ X) ∧ put n o₁ o₂ (0 : Matrix (Fin p) (Fin q) R) = 0 ∧ (∀ X : Matrix (Fin p) (Fin q) R, (put n o₁ o₂ X)ᵀ = put n o₂ o₁ Xᵀ) ∧ eye R n o₁ o₂ (p + q) = eye R n o₁ o₂ p + eye R n (o₁ + p) (o₂ + p) q ∧ eye R n 0 0 n = 1 ∧ (∀ X : Matrix (Fin p) (Fin q) R, (p = 0 ∨ q = 0) → put n o₁ o₂ X = 0) ∧ (∀ X : Matrix (Fin n) (Fin n) R, put n 0 0 X = X) := by sorry
