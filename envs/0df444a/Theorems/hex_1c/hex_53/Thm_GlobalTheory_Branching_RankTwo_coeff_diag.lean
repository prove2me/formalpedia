-- Prove2me | Theorems.hex_1c.hex_53.Thm_GlobalTheory_Branching_RankTwo_coeff_diag
-- name    : GlobalTheory.Branching.RankTwo.coeff_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:33:53.268371+00:00
-- url     : https://prove2.me/theorems/1c53abb1-c672-599e-97b7-04fca24ec1b9
-- title:
--   Rank Two: coeff diag
-- statement:
--   The Rank Two construction uses the coeff diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L12-L26

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BranchingRankTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
noncomputable section
open GlobalTheory GlobalTheory.Branching GlobalTheory.Branching.RankTwo

theorem GlobalTheory.Branching.RankTwo.coeff_diag {σ : Type} [Fintype σ] (d : σ → ℂ) (f : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    coeff m (aeval (fun v => C (d v) * X v : σ → MvPolynomial σ ℂ) f) = (∏ v, d v ^ m v) * coeff m f := by sorry
