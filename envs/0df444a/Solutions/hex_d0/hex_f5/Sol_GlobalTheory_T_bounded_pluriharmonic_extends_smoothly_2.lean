-- Prove2me | solution 2 for GlobalTheory.T.bounded_pluriharmonic_extends_smoothly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:27.902975+00:00
-- url     : https://prove2.me/submissions/447f346b-06bf-4da1-9573-6eed868c9edf

import Mathlib
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedPluriharmonicExtendsSmoothly
import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_36.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedPluriharmonicExtendsSmoothlyStatement
import Theorems.hex_6b.hex_1f.Thm_GlobalTheory_BdExtend_smooth_extension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e : ℕ) (M : Man e), M.FromSec → ∀ (σ : Fin (M.n + 1)) (Θ : LocPot (M.X σ)) (u : M.X σ → ℝ) (C : ℝ), IsPotential (M.A σ) Θ → (M.A σ).SmoothOn (M.Z σ)ᶜ u → (∀ j, ∀ y ∈ ((M.A σ).chart j).target, ((M.A σ).chart j).symm y ∉ M.Z σ → ∀ w, GlobalTheory.Mean4O.leviAt (M.A σ) (Θ + LocPot.ofFun u) j y w = 0) → (∀ x, x ∉ M.Z σ → |u x| ≤ C * Real.log (M.r σ x)) → ∃ g : M.X σ → ℝ, (M.A σ).Smooth g ∧ ∀ x, x ∉ M.Z σ → g x = u x := by
  first | exact @GlobalTheory.BdExtend.smooth_extension | exact GlobalTheory.BdExtend.smooth_extension | (intros; apply GlobalTheory.BdExtend.smooth_extension <;> assumption)
end _root_.GlobalTheory.T
