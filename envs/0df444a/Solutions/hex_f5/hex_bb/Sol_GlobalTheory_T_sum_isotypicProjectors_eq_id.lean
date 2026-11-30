-- Prove2me | solution 1 for GlobalTheory.T.sum_isotypicProjectors_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:17:45.107626+00:00
-- url     : https://prove2.me/submissions/cffae7fd-1c51-443a-98d3-4ccb576792f0

import Mathlib
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumIsotypicProjectorsEqId
import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_24.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumIsotypicProjectorsEqIdStatement
import Theorems.hex_ca.hex_0c.Thm_GlobalTheory_CokerL_sum_isoProj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (P : PhiMod O K l e a ι) (Δ : Descent P) (v : Vec K a ι), ∑ c : ZMod e, GlobalTheory.CokerL.isoProj Δ c v = v := by
  first | exact @GlobalTheory.CokerL.sum_isoProj | exact GlobalTheory.CokerL.sum_isoProj | (intros; apply GlobalTheory.CokerL.sum_isoProj <;> assumption)
end _root_.GlobalTheory.T
