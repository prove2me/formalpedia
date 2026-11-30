-- Prove2me | Theorems.hex_07.hex_81.Thm_GlobalTheory_exists_smul_eq_one_tmul_of_isFractionRing
-- name    : GlobalTheory.exists_smul_eq_one_tmul_of_isFractionRing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:27:26.431836+00:00
-- url     : https://prove2.me/theorems/0781faf6-06d7-5fe1-b38e-dc595623d9df
-- title:
--   Global Theory: exists smul eq one tmul of is Fraction Ring
-- statement:
--   The Global Theory construction uses the exists smul eq one tmul of is Fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorPointsSeparate.lean#L8-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorPointsSeparate.lean#L8-L28

import Mathlib
import Definitions.hex_f3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPointsSeparate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.exists_smul_eq_one_tmul_of_isFractionRing (R K : Type) [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (C' : Type) [CommRing C'] [Algebra R C']
    (w : K ⊗[R] C') : ∃ s : R, s ≠ 0 ∧ ∃ c : C', s • w = (1 : K) ⊗ₜ[R] c := by sorry
