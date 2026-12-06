-- Prove2me | Theorems.hex_12.hex_ac.Thm_GlobalTheory_GoodTop_exists_logCutoff_hyperplanes
-- name    : GlobalTheory.GoodTop.exists_logCutoff_hyperplanes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:16:54.403101+00:00
-- url     : https://prove2.me/theorems/12ac7e0c-ac95-5698-8d68-381de4355fda
-- title:
--   Good Top: exists log Cutoff hyperplanes
-- statement:
--   The Good Top construction uses the exists log Cutoff hyperplanes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogCutoffCoordinateHyperplanesPoincareBoun.lean#L197-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogCutoffCoordinateHyperplanesPoincareBoun.lean#L197-L280

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_b5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogCutoffBoundedPoincareGradient
import Definitions.hex_e2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogCutoffCoordinateHyperplanesPoincareBoun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
open GlobalTheory GlobalTheory.GoodTop
open MeasureTheory Filter Topology
open scoped ContDiff Matrix
set_option autoImplicit false

theorem GlobalTheory.GoodTop.exists_logCutoff_hyperplanes {n : ℕ} (S : Finset (Fin n)) :
    ∃ (C : ℝ) (χ : ℕ → _root_.ReciprocityTheory.L2DbarEstimates.V n → ℝ),
    (∀ k, ContDiff ℝ ∞ (χ k)) ∧ (∀ k v, 0 ≤ χ k v ∧ χ k v ≤ 1) ∧
    (∀ k v, (∃ a ∈ S, v a = 0) → χ k =ᶠ[𝓝 v] fun _ => 0) ∧
    (∀ v : _root_.ReciprocityTheory.L2DbarEstimates.V n, (∀ a ∈ S, v a ≠ 0) → ∀ᶠ k in atTop, χ k =ᶠ[𝓝 v] fun _ => 1) ∧
    ∀ k v b, ‖_root_.GlobalTheory.dbar (fun x => (χ k x : ℂ)) v (_root_.GlobalTheory.GoodMetric.coordVec b)‖ *
      _root_.GlobalTheory.GoodMetric.poinWt S v b ≤ C := by sorry
