-- Prove2me | Theorems.hex_2a.hex_2e.Thm_GlobalTheory_CompBounds_compBounds
-- name    : GlobalTheory.CompBounds.compBounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:10:55.85778+00:00
-- url     : https://prove2.me/theorems/2a2e23ba-8b7c-47f8-9d72-a32594b2ab80
-- title:
--   Comp Bounds: comp Bounds
-- statement:
--   The Comp Bounds construction uses the comp Bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscBoundaryDistanceEstimate.lean#L91-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscBoundaryDistanceEstimate.lean#L91-L223

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ef.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSectionSmoothPolydiscStatement
import Definitions.hex_42.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothBoundedGradientOnHalfBallStatement
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqGradientIdentityStatement
import Definitions.hex_98.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscBoundaryDistanceEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.CompBounds

theorem GlobalTheory.CompBounds.compBounds : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X) (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin m → Option (Fin e)), IsBoundary A L s D → IsAdaptedPolydisc A D ψ σ → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.ball (0 : Fin e → ℂ) ρ, ψ.symm z ∉ ⋃ i, D i → ∀ w : Fin e → ℂ, (∀ (i : Fin m) (k : Fin e), σ i = some k → ‖w k‖ ^ 2 ≤ ‖w k‖ ^ 2 / (‖z k‖ ^ 2 * tOf (z k) ^ 2)) ∧ ∀ i : Fin m, gradSqAt ψ (rComp L s i) z w / rComp L s i (ψ.symm z) ^ 2 ≤ Option.elim (σ i) 0 (fun k => ‖w k‖ ^ 2 / (‖z k‖ ^ 2 * tOf (z k) ^ 2)) + C * ∑ k, ‖w k‖ ^ 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → δ * Option.elim (σ i) 0 (fun k => ‖w k‖ ^ 2 / (‖z k‖ ^ 2 * tOf (z k) ^ 2)) / (36 * Real.pi ^ 3) - δ * C * ∑ k, ‖w k‖ ^ 2 ≤ gradSqAt ψ (rComp L s i) z w / rComp L s i (ψ.symm z) ^ 2 := by sorry
