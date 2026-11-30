-- Prove2me | Theorems.hex_0d.hex_f5.Thm_GlobalTheory_CoeffComplete_norm_intCoord_le_one
-- name    : GlobalTheory.CoeffComplete.norm_intCoord_le_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:58:37.323059+00:00
-- url     : https://prove2.me/theorems/0df5d653-f9a7-5490-92ef-c40134e90aa3
-- title:
--   Coeff Complete: norm int Coord le one
-- statement:
--   The Coeff Complete construction uses the norm int Coord le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceOfFinitePadicIntUnitBall.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceOfFinitePadicIntUnitBall.lean#L19-L20

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_d9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceOfFinitePadicIntUnitBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.CoeffComplete
open Filter Topology
variable {l : ℕ} [Fact l.Prime] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [NormedField K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]

theorem GlobalTheory.CoeffComplete.norm_intCoord_le_one {ι : Type} [Fintype ι] (v : ι → ℤ_[l]) : ‖v‖ ≤ 1 := by sorry
