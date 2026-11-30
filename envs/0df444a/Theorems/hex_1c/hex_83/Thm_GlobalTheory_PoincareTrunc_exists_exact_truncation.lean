-- Prove2me | Theorems.hex_1c.hex_83.Thm_GlobalTheory_PoincareTrunc_exists_exact_truncation
-- name    : GlobalTheory.PoincareTrunc.exists_exact_truncation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:04:58.936309+00:00
-- url     : https://prove2.me/theorems/1c83b5d7-fd31-5d53-a38f-b10577fc787a
-- title:
--   Poincare Trunc: exists exact truncation
-- statement:
--   The Poincare Trunc construction uses the exists exact truncation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryPshExhaustionWeights.lean#L16-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryPshExhaustionWeights.lean#L16-L116

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSet
import Definitions.hex_88.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialBoundarySmoothStatement
import Definitions.hex_4f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialPshStatement
import Definitions.hex_71.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySublevelClosureComplementStatement
import Definitions.hex_6e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPshExhaustionWeights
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
open GlobalTheory GlobalTheory.PoincareTrunc
open Filter Topology
open scoped ContDiff

theorem GlobalTheory.PoincareTrunc.exists_exact_truncation : ∀ (e : ℕ) (X : Type) [TopologicalSpace X]
    (A : FinHolAtlas e X) (Om : LocPot X) (Z : Set X) (u : X → ℝ) (M : ℝ), 2 ≤ M → IsClosed Z →
    IsPotential A Om → IsPsh A Om → A.SmoothOn Zᶜ u → (∀ x ∈ Zᶜ, u x ≤ 0) →
    (∀ x j, ∀ y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (Om.U x ∩ Zᶜ), ∀ w : Fin e → ℂ,
      0 ≤ levi ((fun z => Om.φ x z + u z) ∘ (A.chart j).symm) y w) →
    (∀ a : ℝ, closure {x | x ∈ Zᶜ ∧ -a ≤ u x} ⊆ Zᶜ) →
    ∃ v : X → ℝ, A.Smooth v ∧ IsPsh A (Om + LocPot.ofFun v) ∧
      (∀ x ∈ Zᶜ, u x ≤ v x ∧ v x ≤ 0) ∧ ∀ x ∈ Zᶜ, -M + 2 ≤ u x → v x = u x := by sorry
