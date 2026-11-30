-- Prove2me | Theorems.hex_34.hex_17.Thm_GlobalTheory_Branching_RankTwo_supp_image
-- name    : GlobalTheory.Branching.RankTwo.supp_image
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:15:35.695337+00:00
-- url     : https://prove2.me/theorems/3417ecee-74f2-5ac8-9c24-d642f4100043
-- title:
--   Rank Two: supp image
-- statement:
--   The Rank Two construction uses the supp image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L125-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L125-L137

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
variable {H : Type} [Group H] {ι : H →* GL (Fin 1) ℂ}

theorem GlobalTheory.Branching.RankTwo.supp_image (hs : Separates ι) (lam : DomWeight 2) (mu : DomWeight 1)
    (T : (smallRep ι mu).IntertwiningMap (resRep ι h12 lam)) (m : Fin 2 × Fin 2 →₀ ℕ)
    (hm : coeff m (T (one' mu)).1 ≠ 0) : mu.w 0 = lam.w 1 + (m (0, 0) : ℕ) := by sorry
