-- Prove2me | Theorems.hex_2f.hex_6e.Thm_GlobalTheory_T_exists_testFunction_reproducing_laplacianPoly_solutions
-- name    : GlobalTheory.T.exists_testFunction_reproducing_laplacianPoly_solutions
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T05:44:47.645711+00:00
-- url     : https://prove2.me/theorems/2f6e34aa-897d-5deb-b982-361e96ef3f19
-- title:
--   T: exists test Function reproducing laplacian Poly solutions
-- statement:
--   The T construction uses the exists test Function reproducing laplacian Poly solutions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTestFunctionReproducingLaplacianPolySolutiStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTestFunctionReproducingLaplacianPolySolutiStatement.lean#L9-L13

import Mathlib
import Definitions.hex_7b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionReproducingLaplacianPolySoluti
import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_84.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionReproducingLaplacianPolySolutiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_testFunction_reproducing_laplacianPoly_solutions : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (ν : Measure (Lie E a)),
    ν.IsAddHaarMeasure → ∀ p : Polynomial ℂ, p ≠ 0 → ∃ α : Lie E a → ℂ, IsTest (invSet E a) α ∧
      ∀ f : Lie E a → ℂ, ContDiffOn ℝ ∞ f (invSet E a) → (∀ y ∈ invSet E a, polyF E a p f y = 0) →
        ∫ y, α y * f y ∂ν = f (oneL E a) := by sorry
