-- Prove2me | Theorems.hex_01.hex_7d.Thm_GlobalTheory_SUCong_levSurj_unitOne
-- name    : GlobalTheory.SUCong.levSurj_unitOne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:38:45.122982+00:00
-- url     : https://prove2.me/theorems/017d351e-fc96-51ec-a64d-ddd89cd9b081
-- title:
--   SUCong: lev Surj unit One
-- statement:
--   The SUCong construction uses the lev Surj unit One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapSurjectiveSkew.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapSurjectiveSkew.lean#L22-L30

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_5d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceLiftLieElementStatement
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormHasUnitVectorStatement
import Definitions.hex_b0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruencePrescribedDetStatement
import Definitions.hex_f5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapSurjectiveSkew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong

theorem GlobalTheory.SUCong.levSurj_unitOne : ∀ {R : Type} [CommRing R] (τ : R →+* R) (p : R), (∀ a, τ (τ a) = a) → τ p = p →
    (∀ a, τ a = a → (¬ ∃ s, a = p * s) → IsUnit a) → (¬ ∃ s, p * s = 1) → ∀ s, IsUnit (1 + p * s) := by sorry
