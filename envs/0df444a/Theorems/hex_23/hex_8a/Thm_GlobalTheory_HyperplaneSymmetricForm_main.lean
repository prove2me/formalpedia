-- Prove2me | Theorems.hex_23.hex_8a.Thm_GlobalTheory_HyperplaneSymmetricForm_main
-- name    : GlobalTheory.HyperplaneSymmetricForm.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:20:37.362645+00:00
-- url     : https://prove2.me/theorems/238af6c3-151b-56b5-bab8-acc1ea43679f
-- title:
--   Hyperplane Symmetric Form: main
-- statement:
--   The Hyperplane Symmetric Form construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHyperplane.lean#L63-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHyperplane.lean#L63-L122

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_5e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperplane
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.HyperplaneSymmetricForm

theorem GlobalTheory.HyperplaneSymmetricForm.main {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hd : A.det ≠ 0)
    (hs : GlobalTheory.LKTrip.sigPosH hA = 1) (z : Fin n → ℂ) (hz : 0 < (star z ⬝ᵥ A *ᵥ z).re)
    (x : Fin n → ℂ) (hx : x ≠ 0) :
    (star z ⬝ᵥ A *ᵥ z).re * (star x ⬝ᵥ A *ᵥ x).re < 2 * ‖star z ⬝ᵥ A *ᵥ x‖ ^ 2 := by sorry
