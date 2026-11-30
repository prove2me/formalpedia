-- Prove2me | Theorems.hex_1c.hex_5d.Thm_GroundTheory_Automorphic_Reduction_pair_sub_ge
-- name    : GroundTheory.Automorphic.Reduction.pair_sub_ge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:51:46.157375+00:00
-- url     : https://prove2.me/theorems/1c5d0536-2e6b-49df-9e5e-6ea0ebed7c68
-- title:
--   Reduction: pair sub ge
-- statement:
--   The Reduction construction uses the pair sub ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeTorus.lean#L28-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeTorus.lean#L28-L39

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

theorem GroundTheory.Automorphic.Reduction.pair_sub_ge (hx : ∀ l : Fin m, L ≤ x l.castSucc - x l.succ) {i j : Fin (m + 1)}
    (hij : i < j) : ((m : ℝ) + 1) * min L 0 ≤ x i - x j := by sorry
