-- Prove2me | Theorems.hex_31.hex_29.Thm_GlobalTheory_PoincSmooth_smoothOn_nhd_off_boundary
-- name    : GlobalTheory.PoincSmooth.smoothOn_nhd_off_boundary
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:09:29.617894+00:00
-- url     : https://prove2.me/theorems/3129ed71-5672-58cf-b011-25aa01535da3
-- title:
--   Poinc Smooth: smooth On nhd off boundary
-- statement:
--   The Poinc Smooth construction uses the smooth On nhd off boundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothOnNhdOffBoundary.lean#L22-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothOnNhdOffBoundary.lean#L22-L77

import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_3d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOnNhdOffBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.PoincSmooth
open scoped ContDiff

theorem GlobalTheory.PoincSmooth.smoothOn_nhd_off_boundary : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas d X) (m : ℕ)
    (α : LocPot X) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ), IsPotential A α →
    (∀ i, IsPotential A (Λ i) ∧ IsSection A (Λ i) (σ i)) → (∀ i y, normSec (Λ i) (σ i) y ≤ 1) →
    ∀ x, x ∉ boundary σ → ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ⊆ (poincarePot α Λ σ c).U x ∧
      A.SmoothOn O ((poincarePot α Λ σ c).φ x) := by sorry
