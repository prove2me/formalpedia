-- Prove2me | Theorems.hex_20.hex_88.Thm_GlobalTheory_RadCov_mul_eq_zero_of_mulVec_mulVec
-- name    : GlobalTheory.RadCov.mul_eq_zero_of_mulVec_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:26:32.428887+00:00
-- url     : https://prove2.me/theorems/20884e4a-1e9d-5aad-9e25-9ec1980b47fc
-- title:
--   Rad Cov: mul eq zero of mul Vec mul Vec
-- statement:
--   The Rad Cov construction uses the mul eq zero of mul Vec mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BiorthogonalBlockFramesTriangular.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BiorthogonalBlockFramesTriangular.lean#L8-L13

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_d4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BiorthogonalBlockFramesTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.RadCov

theorem GlobalTheory.RadCov.mul_eq_zero_of_mulVec_mulVec {p q n : ℕ} {A : Matrix (Fin p) (Fin n) ℂ}
    {B : Matrix (Fin n) (Fin q) ℂ} (h : ∀ x, A *ᵥ (B *ᵥ x) = 0) : A * B = 0 := by sorry
