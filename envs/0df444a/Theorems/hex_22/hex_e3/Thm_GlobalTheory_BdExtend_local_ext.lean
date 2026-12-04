-- Prove2me | Theorems.hex_22.hex_e3.Thm_GlobalTheory_BdExtend_local_ext
-- name    : GlobalTheory.BdExtend.local_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:40:41.922609+00:00
-- url     : https://prove2.me/theorems/22e32d7d-4c6e-58d6-aae6-34106014340e
-- title:
--   Bd Extend: local ext
-- statement:
--   The Bd Extend construction uses the local ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedPluriharmonicExtendsSmoothly.lean#L192-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedPluriharmonicExtendsSmoothly.lean#L192-L243

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
import Definitions.hex_e6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicLogSingularExtendStatement
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedPluriharmonicExtendsSmoothly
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
noncomputable section
open GlobalTheory GlobalTheory.BdExtend
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}

theorem GlobalTheory.BdExtend.local_ext {Z : Set X} (hZ : IsClosed Z) {r : X → ℝ} {L : LocPot X} {s : X → X → ℂ} (hs : IsBdSec A Z r L s)
    {n : ℕ} {W : Fin n → Set X} (hW : IsSNC A L s (fun _ => 1) W) {Θ : LocPot X} {u : X → ℝ} {C : ℝ}
    (hΘ : IsPotential A Θ) (hu : A.SmoothOn Zᶜ u)
    (hL : ∀ j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∉ Z → ∀ w, leviAt A (Θ + LocPot.ofFun u) j y w = 0)
    (hC : ∀ x, x ∉ Z → |u x| ≤ C * Real.log (r x)) (x : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ g : X → ℝ, A.SmoothOn V g ∧ ∀ y ∈ V, y ∉ Z → g y = u y := by sorry
