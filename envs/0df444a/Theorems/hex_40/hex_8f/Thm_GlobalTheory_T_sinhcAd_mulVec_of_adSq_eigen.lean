-- Prove2me | Theorems.hex_40.hex_8f.Thm_GlobalTheory_T_sinhcAd_mulVec_of_adSq_eigen
-- name    : GlobalTheory.T.sinhcAd_mulVec_of_adSq_eigen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:49:39.887139+00:00
-- url     : https://prove2.me/theorems/408fc042-b09c-5125-84f8-d29e3c0a73b4
-- title:
--   T: sinhc Ad mul Vec of ad Sq eigen
-- statement:
--   The T construction uses the sinhc Ad mul Vec of ad Sq eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SinhcAdMulVecOfAdSqEigenStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SinhcAdMulVecOfAdSqEigenStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a5.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SinhcAdMulVecOfAdSqEigen
import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_34.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SinhcAdMulVecOfAdSqEigenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sinhcAd_mulVec_of_adSq_eigen : ∀ (p q : ℕ) (Y : Mat p q) (v : Ix p q × Ix p q → ℂ) (x : ℝ), (adMat Y ^ 2) *ᵥ v = ((x : ℂ) ^ 2) • v → sinhcAd Y *ᵥ v = ((shc x : ℝ) : ℂ) • v := by sorry
