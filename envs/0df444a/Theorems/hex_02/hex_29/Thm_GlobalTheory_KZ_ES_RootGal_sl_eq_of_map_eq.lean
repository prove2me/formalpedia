-- Prove2me | Theorems.hex_02.hex_29.Thm_GlobalTheory_KZ_ES_RootGal_sl_eq_of_map_eq
-- name    : GlobalTheory.KZ.ES.RootGal.sl_eq_of_map_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:47:01.231891+00:00
-- url     : https://prove2.me/theorems/0229d18b-4b5d-5cbb-83c7-f84db5a6b5f5
-- title:
--   Root Gal: sl eq of map eq
-- statement:
--   The Root Gal construction uses the sl eq of map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootFFiniteGaloisIsPGroup.lean#L115-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootFFiniteGaloisIsPGroup.lean#L115-L121

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.ES.RootGal.sl_eq_of_map_eq (X : Tower Ω ε) {M : ℕ} {f : X.K} (hf : Lev X M f) {γ δ : SL(2, ℤ)}
    (h : SpecialLinearGroup.map (Int.castRingHom (ZMod M)) γ = SpecialLinearGroup.map (Int.castRingHom (ZMod M)) δ) :
    X.sl (ofSL γ) f = X.sl (ofSL δ) f := by sorry
