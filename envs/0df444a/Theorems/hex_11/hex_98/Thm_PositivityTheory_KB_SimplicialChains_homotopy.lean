-- Prove2me | Theorems.hex_11.hex_98.Thm_PositivityTheory_KB_SimplicialChains_homotopy
-- name    : PositivityTheory.KB.SimplicialChains.homotopy
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:36:30.728374+00:00
-- url     : https://prove2.me/theorems/1198e163-7655-5299-b62b-046ce0d32e15
-- title:
--   Simplicial Chains: homotopy
-- statement:
--   The Simplicial Chains construction uses the homotopy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L272-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L272-L276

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

theorem PositivityTheory.KB.SimplicialChains.homotopy (a : G) (m : ℕ) (z : HC G (m + 1)) :
    ibd G (m + 1) (hI a (m + 1) z) + hI a m (ibd G m z) =
      z - icmap (MulAut.conj a⁻¹).toMonoidHom (m + 1) z := by sorry
