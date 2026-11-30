-- Prove2me | Theorems.hex_17.hex_2c.Thm_GlobalTheory_Branching_RankTwo_small_const
-- name    : GlobalTheory.Branching.RankTwo.small_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:23:37.846319+00:00
-- url     : https://prove2.me/theorems/172cc83b-a335-4b28-9cbe-f59cdaf73f64
-- title:
--   Rank Two: small const
-- statement:
--   The Rank Two construction uses the small const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L53-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L53-L67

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

theorem GlobalTheory.Branching.RankTwo.small_const (mu : DomWeight 1) (f : nablaSq ℂ 1 mu) :
    (f : MvPolynomial (Fin 1 × Fin 1) ℂ) = C (coeff 0 f.1) := by sorry
