-- Prove2me | Theorems.hex_1d.hex_1f.Thm_GlobalTheory_BdExtend_local_shape
-- name    : GlobalTheory.BdExtend.local_shape
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:29:15.636138+00:00
-- url     : https://prove2.me/theorems/1d1fe740-a609-5d13-ada5-b6a590e104c3
-- title:
--   Bd Extend: local shape
-- statement:
--   The Bd Extend construction uses the local shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedPluriharmonicExtendsSmoothly.lean#L140-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedPluriharmonicExtendsSmoothly.lean#L140-L190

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

theorem GlobalTheory.BdExtend.local_shape {Z : Set X} {r : X → ℝ} {L : LocPot X} {s : X → X → ℂ} (hs : IsBdSec A Z r L s) {n : ℕ}
    {W : Fin n → Set X} (hW : IsSNC A L s (fun _ => 1) W) (x : X) :
    ∃ ψ : OpenPartialHomeomorph X (Fin e → ℂ), IsCompatChart A ψ ∧ x ∈ ψ.source ∧ ∃ S : Finset (Fin e),
      (∀ i ∈ S, ψ x i = 0) ∧ ∃ B : ℝ, ∀ᶠ z in 𝓝 (ψ x), z ∈ ψ.target ∧ (ψ.symm z ∉ Z ↔ ∀ i ∈ S, z i ≠ 0) ∧
        (ψ.symm z ∉ Z → r (ψ.symm z) ≤ B - 2 * ∑ i ∈ S, Real.log ‖z i‖) := by sorry
