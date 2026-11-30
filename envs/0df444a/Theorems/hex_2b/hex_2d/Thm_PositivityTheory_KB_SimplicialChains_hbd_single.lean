-- Prove2me | Theorems.hex_2b.hex_2d.Thm_PositivityTheory_KB_SimplicialChains_hbd_single
-- name    : PositivityTheory.KB.SimplicialChains.hbd_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:20:34.317681+00:00
-- url     : https://prove2.me/theorems/2b2de746-0cda-45da-8b17-8c5c8a350f28
-- title:
--   Simplicial Chains: hbd single
-- statement:
--   The Simplicial Chains construction uses the hbd single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L28-L31

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {X Y Z : Type}

theorem PositivityTheory.KB.SimplicialChains.hbd_single (n : ℕ) (t : Fin (n + 1) → X) :
    hbd X n (Finsupp.single t 1) =
      ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) • Finsupp.single (t ∘ j.succAbove) (1 : ℝ) := by sorry
