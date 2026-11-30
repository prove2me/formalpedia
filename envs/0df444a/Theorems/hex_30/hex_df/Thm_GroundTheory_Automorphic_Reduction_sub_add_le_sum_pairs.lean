-- Prove2me | Theorems.hex_30.hex_df.Thm_GroundTheory_Automorphic_Reduction_sub_add_le_sum_pairs
-- name    : GroundTheory.Automorphic.Reduction.sub_add_le_sum_pairs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:47:05.713839+00:00
-- url     : https://prove2.me/theorems/30dfce86-e8d8-5ae9-85c8-26fccc8ea12f
-- title:
--   Reduction: sub add le sum pairs
-- statement:
--   The Reduction construction uses the sub add le sum pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeTorus.lean#L41-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeTorus.lean#L41-L57

import Mathlib
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Finset Real
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Reduction
variable {m : ℕ} {x : Fin (m + 1) → ℝ} {L : ℝ}

theorem GroundTheory.Automorphic.Reduction.sub_add_le_sum_pairs (hx : ∀ l : Fin m, L ≤ x l.castSucc - x l.succ) (l : Fin m) :
    x l.castSucc - x l.succ +
        (Fintype.card (StrictUpperIndex (Fin (m + 1))) : ℝ) * (((m : ℝ) + 1) * min L 0) ≤
      ∑ p : StrictUpperIndex (Fin (m + 1)), (x p.1.1 - x p.1.2) := by sorry
