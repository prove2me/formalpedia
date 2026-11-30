-- Prove2me | solution 1 for GlobalTheory.T.completeSpace_of_finite_padicInt_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:38:39.003859+00:00
-- url     : https://prove2.me/submissions/8ffe664f-8a29-435e-8794-fafcd3542fd5

import Mathlib
import Definitions.hex_d9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceOfFinitePadicIntUnitBall
import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_ad.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceOfFinitePadicIntUnitBallStatement
import Theorems.hex_23.hex_5f.Thm_GlobalTheory_CoeffComplete_completeSpace_of_finite_unitBall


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K], CompleteSpace K := by
  first | exact @GlobalTheory.CoeffComplete.completeSpace_of_finite_unitBall | exact GlobalTheory.CoeffComplete.completeSpace_of_finite_unitBall | (intros; apply GlobalTheory.CoeffComplete.completeSpace_of_finite_unitBall <;> assumption)
end _root_.GlobalTheory.T
