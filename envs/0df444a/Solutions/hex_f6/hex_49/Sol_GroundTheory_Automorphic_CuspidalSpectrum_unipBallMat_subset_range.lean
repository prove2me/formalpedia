-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.unipBallMat_subset_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:17:17.184482+00:00
-- url     : https://prove2.me/submissions/9ea55927-32f3-4e61-9b4e-51ba0f660a98

import Mathlib
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_0d.hex_ee.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_MixedDifference
import Definitions.hex_0b.hex_8d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DiffBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (R : ℝ) :
    unipBallMat (K := K) (n := n) R ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n) := by
  intro A hA
  refine ⟨⟨A, 2 - A, ?_, ?_⟩, rfl⟩
  · have := hA.2
    calc A * (2 - A) = 1 - (A - 1) * (A - 1) := by noncomm_ring
      _ = 1 := by rw [this, sub_zero]
  · have := hA.2
    calc (2 - A) * A = 1 - (A - 1) * (A - 1) := by noncomm_ring
      _ = 1 := by rw [this, sub_zero]
end GroundTheory.Automorphic.CuspidalSpectrum
