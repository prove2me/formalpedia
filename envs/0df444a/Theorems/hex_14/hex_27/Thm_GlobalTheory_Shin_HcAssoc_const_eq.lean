-- Prove2me | Theorems.hex_14.hex_27.Thm_GlobalTheory_Shin_HcAssoc_const_eq
-- name    : GlobalTheory.Shin.HcAssoc.const_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:38:19.600095+00:00
-- url     : https://prove2.me/theorems/1427c13e-36a4-5a88-bd99-f5f1bfc50eac
-- title:
--   Hc Assoc: const eq
-- statement:
--   The Hc Assoc construction uses the const eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L315-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLAssoc.lean#L315-L348

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcAssoc
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]

theorem GlobalTheory.Shin.HcAssoc.const_eq [Finite F] {a b c n : ℕ} (hn : n = a + b + c) (S : ℂ) :
    (Nat.card {p : GL (Fin n) F // InPar (a + b) p} : ℂ)⁻¹ *
      ((Nat.card {p : GL (Fin (a + b)) F // InPar a p} : ℂ)⁻¹ * (Nat.card (GL (Fin (a + b)) F) : ℂ) * S) =
    (Nat.card {p : GL (Fin n) F // InPar a p} : ℂ)⁻¹ *
      ((Nat.card {p : GL (Fin (b + c)) F // InPar b p} : ℂ)⁻¹ * (Nat.card (GL (Fin (b + c)) F) : ℂ) * S) := by sorry
