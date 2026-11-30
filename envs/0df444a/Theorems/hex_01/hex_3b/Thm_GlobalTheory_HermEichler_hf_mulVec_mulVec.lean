-- Prove2me | Theorems.hex_01.hex_3b.Thm_GlobalTheory_HermEichler_hf_mulVec_mulVec
-- name    : GlobalTheory.HermEichler.hf_mulVec_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:36:37.363826+00:00
-- url     : https://prove2.me/theorems/013bbdb5-bd91-4f6f-a7e7-2f66c8f1e640
-- title:
--   Herm Eichler: hf mul Vec mul Vec
-- statement:
--   The Herm Eichler construction uses the hf mul Vec mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L78-L81

import Mathlib
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HermEichler
variable {R : Type} [CommRing R] (c : R →+* R) {n m : ℕ} (J : Matrix (Fin n) (Fin n) R)

theorem GlobalTheory.HermEichler.hf_mulVec_mulVec (A : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) :
    hf c J (A *ᵥ u) (A *ᵥ v) = hf c (Aᵀ * J * A.map c) u v := by sorry
