-- Prove2me | Theorems.hex_27.hex_02.Thm_PositivityTheory_KB_SimplicialChains_ph_single
-- name    : PositivityTheory.KB.SimplicialChains.ph_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:20:01.616514+00:00
-- url     : https://prove2.me/theorems/2702210e-62c9-50d1-a187-d67d5ec3ed90
-- title:
--   Simplicial Chains: ph single
-- statement:
--   The Simplicial Chains construction uses the ph single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L180-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L180-L182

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
variable {G : Type} [Group G]

theorem PositivityTheory.KB.SimplicialChains.ph_single (n : ℕ) (x : Fin (n + 1) → G) (r : ℝ) :
    ph n (Finsupp.single x r) = Finsupp.single (rat x) r := by sorry
