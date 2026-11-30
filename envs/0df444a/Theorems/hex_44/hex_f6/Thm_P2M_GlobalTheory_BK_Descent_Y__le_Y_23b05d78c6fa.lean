-- Prove2me | Theorems.hex_44.hex_f6.Thm_P2M_GlobalTheory_BK_Descent_Y__le_Y_23b05d78c6fa
-- name    : P2M_GlobalTheory_BK_Descent_Y__le_Y_23b05d78c6fa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T13:05:49.567884+00:00
-- url     : https://prove2.me/theorems/44f6525a-0709-51bd-99a9-f9d51d0015e5
-- title:
--   P2 M Global Theory BK Descent Y  le Y 23b05d78c6fa: P2 M Global Theory BK Descent Y  le Y 23b05d78c6fa
-- statement:
--   The P2 M Global Theory BK Descent Y  le Y 23b05d78c6fa construction uses the P2 M Global Theory BK Descent Y  le Y 23b05d78c6fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TameDescentExtendedActionExtraVector.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TameDescentExtendedActionExtraVector.lean#L70-L73

import Mathlib
import Definitions.hex_7c.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsEqAlgebraMapAddPowMul
import Definitions.hex_9f.hex_14.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TameDescentExtendedActionExtraVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
  [TameDescentExponentData K l e a]
open GlobalTheory.BK.Descent
variable {P : PhiMod O K l e a ι} (Δ : Descent P)
omit [NeZero e]

theorem P2M_GlobalTheory_BK_Descent_Y__le_Y_23b05d78c6fa (η : ℕ) : Δ.Y' η ≤ Δ.Y η := by sorry

alias «GlobalTheory».«BK».«Descent».«Y'_le_Y» := P2M_GlobalTheory_BK_Descent_Y__le_Y_23b05d78c6fa
