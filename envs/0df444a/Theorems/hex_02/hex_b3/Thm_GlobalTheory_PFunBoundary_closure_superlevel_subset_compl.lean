-- Prove2me | Theorems.hex_02.hex_b3.Thm_GlobalTheory_PFunBoundary_closure_superlevel_subset_compl
-- name    : GlobalTheory.PFunBoundary.closure_superlevel_subset_compl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:48:53.862007+00:00
-- url     : https://prove2.me/theorems/02b34f96-3957-4854-bc4d-6f7a7fd63bd2
-- title:
--   PFun Boundary: closure superlevel subset compl
-- statement:
--   The PFun Boundary construction uses the closure superlevel subset compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySublevelClosureComplement.lean#L43-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySublevelClosureComplement.lean#L43-L79

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_fa.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySublevelClosureComplement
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
open GlobalTheory GlobalTheory.PFunBoundary
open Filter Topology

theorem GlobalTheory.PFunBoundary.closure_superlevel_subset_compl : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas d X) (m : ℕ) (α : LocPot X)
    (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    IsBoundarySetting A α Λ σ c →
    ∀ a : ℝ, closure {x | x ∈ (boundary σ)ᶜ ∧ -a ≤ pFun Λ σ c x / 2} ⊆ (boundary σ)ᶜ := by sorry
