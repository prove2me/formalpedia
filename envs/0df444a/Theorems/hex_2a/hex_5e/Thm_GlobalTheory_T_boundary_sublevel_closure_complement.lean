-- Prove2me | Theorems.hex_2a.hex_5e.Thm_GlobalTheory_T_boundary_sublevel_closure_complement
-- name    : GlobalTheory.T.boundary_sublevel_closure_complement
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:25:33.457829+00:00
-- url     : https://prove2.me/theorems/2a5e9564-7396-41a4-8b84-3d8b9a328681
-- title:
--   T: boundary sublevel closure complement
-- statement:
--   The T construction uses the boundary sublevel closure complement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySublevelClosureComplementStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySublevelClosureComplementStatement.lean#L9-L13

import Mathlib
import Definitions.hex_fa.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySublevelClosureComplement
import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_71.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySublevelClosureComplementStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.boundary_sublevel_closure_complement : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas d X) (m : ℕ) (α : LocPot X)
    (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    IsBoundarySetting A α Λ σ c →
    ∀ a : ℝ, closure {x | x ∈ (boundary σ)ᶜ ∧ -a ≤ pFun Λ σ c x / 2} ⊆ (boundary σ)ᶜ := by sorry
