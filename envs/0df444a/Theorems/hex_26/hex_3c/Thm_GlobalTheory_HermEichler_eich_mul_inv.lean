-- Prove2me | Theorems.hex_26.hex_3c.Thm_GlobalTheory_HermEichler_eich_mul_inv
-- name    : GlobalTheory.HermEichler.eich_mul_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:59:26.939633+00:00
-- url     : https://prove2.me/theorems/263c7ca7-e783-48db-a351-2b0be7322c86
-- title:
--   Herm Eichler: eich mul inv
-- statement:
--   The Herm Eichler construction uses the eich mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L141-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HfMulVecMulVec.lean#L141-L152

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
variable {R : Type} [CommRing R] {c : R →+* R} {n m : ℕ} {J : Matrix (Fin n) (Fin n) R}

theorem GlobalTheory.HermEichler.eich_mul_inv (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = J i j) {x : Fin n → R}
    {ι : Matrix (Fin n) (Fin m) R} (hxx : hf c J x x = 0) (hιx : ∀ z, hf c J (ι *ᵥ z) x = 0) (a : R) (v : Fin m → R) :
    eich c J x ι a v * eich c J x ι (-a - hf c J (ι *ᵥ v) (ι *ᵥ v)) (-v) = 1 ∧
      eich c J x ι (-a - hf c J (ι *ᵥ v) (ι *ᵥ v)) (-v) * eich c J x ι a v = 1 := by sorry
