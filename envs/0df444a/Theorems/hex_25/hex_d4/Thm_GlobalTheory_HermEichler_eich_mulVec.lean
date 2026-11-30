-- Prove2me | Theorems.hex_25.hex_d4.Thm_GlobalTheory_HermEichler_eich_mulVec
-- name    : GlobalTheory.HermEichler.eich_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:55:09.986864+00:00
-- url     : https://prove2.me/theorems/25d403be-6970-43fe-8d1d-b5a31d7e5c3c
-- title:
--   Herm Eichler: eich mul Vec
-- statement:
--   The Herm Eichler construction uses the eich mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L17-L23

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

theorem GlobalTheory.HermEichler.eich_mulVec (x : Fin n → R) (ι : Matrix (Fin n) (Fin m) R) (a : R) (v : Fin m → R) (t : Fin n → R) :
    eich c J x ι a v *ᵥ t = t + hf c J t x • ((a + c a) • x + ι *ᵥ v) - hf c J t (a • x + ι *ᵥ v) • x := by sorry
