-- Prove2me | Theorems.hex_40.hex_1d.Thm_PositivityTheory_KB_SimplicialChains_chMap_chMap
-- name    : PositivityTheory.KB.SimplicialChains.chMap_chMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:53:43.749602+00:00
-- url     : https://prove2.me/theorems/401d578f-62d8-45da-92dd-9d246bc829f1
-- title:
--   Simplicial Chains: ch Map ch Map
-- statement:
--   The Simplicial Chains construction uses the ch Map ch Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L47-L51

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

theorem PositivityTheory.KB.SimplicialChains.chMap_chMap (f : X → Y) (g : Y → Z) (n : ℕ) (c : HC X n) :
    chMap g n (chMap f n c) = chMap (g ∘ f) n c := by sorry
