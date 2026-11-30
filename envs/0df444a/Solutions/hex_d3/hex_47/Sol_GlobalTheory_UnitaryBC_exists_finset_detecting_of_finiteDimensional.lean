-- Prove2me | solution 1 for GlobalTheory.UnitaryBC.exists_finset_detecting_of_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:36.671785+00:00
-- url     : https://prove2.me/submissions/dd785d3d-cf28-48db-b6c1-c24b4d98dd72

import Mathlib
import Definitions.hex_71.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinitePointsDetect
import Definitions.hex_4f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemOfFiniteDimensionalSpanRightTranslates
import Theorems.hex_fc.hex_53.Thm_GlobalTheory_FinitePointsDetect_finite_points_detect


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.UnitaryBC
namespace GlobalTheory.UnitaryBC
theorem _root_.solution {X : Type} (W : Submodule ℂ (X → ℂ))
    [FiniteDimensional ℂ W] :
    ∃ s : Finset X, ∀ v : W, (∀ x ∈ s, (v : X → ℂ) x = 0) → v = 0 := by
  first
  | exact @_root_.GlobalTheory.FinitePointsDetect.finite_points_detect
  | exact _root_.GlobalTheory.FinitePointsDetect.finite_points_detect
  | (apply _root_.GlobalTheory.FinitePointsDetect.finite_points_detect <;> assumption)
  | (intros; apply _root_.GlobalTheory.FinitePointsDetect.finite_points_detect <;> assumption)
  | (intros; apply @_root_.GlobalTheory.FinitePointsDetect.finite_points_detect <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.FinitePointsDetect.finite_points_detect ..)
end GlobalTheory.UnitaryBC
