-- Prove2me | Theorems.hex_16.hex_00.Thm_GlobalTheory_SUCong_levSurj_cT_cT
-- name    : GlobalTheory.SUCong.levSurj_cT_cT
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:38:45.332619+00:00
-- url     : https://prove2.me/theorems/16000cd7-acf9-5f19-a97c-ab005b8bf422
-- title:
--   SUCong: lev Surj c T c T
-- statement:
--   The SUCong construction uses the lev Surj c T c T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapSurjectiveSkew.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapSurjectiveSkew.lean#L18-L20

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

theorem GlobalTheory.SUCong.levSurj_cT_cT {R : Type} [CommRing R] {n : Type} (τ : R →+* R) (hτ : ∀ a, τ (τ a) = a)
    (M : Matrix n n R) : Formalism.UG.cT τ (Formalism.UG.cT τ M) = M := by sorry
