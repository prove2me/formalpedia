-- Prove2me | Theorems.hex_02.hex_60.Thm_HsVirial_toggle_bad_involutive
-- name    : HsVirial.toggle_bad_involutive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:17.931553+00:00
-- url     : https://prove2.me/theorems/0260a556-021f-56f4-aee2-48463ea34164
-- title:
--   Hs Virial: toggle bad involutive
-- statement:
--   The Hs Virial construction uses the toggle bad involutive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L294-L319
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCMatroid.lean#L294-L319

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Definitions.hex_e0.hex_b0.Def_NBCMatroid
set_option autoImplicit true
open HsVirial
open Set
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]

theorem HsVirial.toggle_bad_involutive {M : Matroid α} {A : Finset α}
    (hA : A ∈ badSpanningSubsets M) :
    toggleEdge
        (toggleEdge A (leastNBCandidate M A (mem_badSpanningSubsets hA).2))
        (leastNBCandidate M
          (toggleEdge A (leastNBCandidate M A (mem_badSpanningSubsets hA).2))
          (by
            have hc := leastNBCandidate_isCandidate (mem_badSpanningSubsets hA).2
            exact ⟨_, mem_nbcCandidates.mpr
              ⟨nbcCandidate_mem_ground (candidate_toggleEdge hc),
                candidate_toggleEdge hc⟩⟩)) = A := by sorry
