-- Prove2me | Theorems.hex_35.hex_8b.Thm_GroundTheory_PAdicHodge_TeichLift_highIndex_coeffB_mul_of
-- name    : GroundTheory.PAdicHodge.TeichLift.highIndex_coeffB_mul_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:48:48.020689+00:00
-- url     : https://prove2.me/theorems/358badfb-603d-4e04-a798-d3604677a1a8
-- title:
--   Teich Lift: high Index coeff B mul of
-- statement:
--   The Teich Lift construction uses the high Index coeff B mul of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaNewton.lean#L327-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaNewton.lean#L327-L369

import Mathlib
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ) {ρ : ℝ}
variable {ρ0 : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.TeichLift.highIndex_coeffB_mul_of {b c : T.B} {ρ ρ₁ : ℝ} (hρ0 : 0 < ρ) (hρρ₁ : ρ < ρ₁) (hρ₁ : ρ₁ < 1)
    (hb : ConvergesAt (T.coeffB b) ρ) (hb1 : ConvergesAt (T.coeffB b) ρ₁)
    (hc : ConvergesAt (T.coeffB c) ρ) (hc1 : ConvergesAt (T.coeffB c) ρ₁) (hb0 : b ≠ 0)
    (hc0 : c ≠ 0) :
    highIndex (T.coeffB (b * c)) ρ = highIndex (T.coeffB b) ρ + highIndex (T.coeffB c) ρ := by sorry
