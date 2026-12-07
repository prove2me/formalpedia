-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_map_range_shift_772aa915374d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:41.110486+00:00
-- url     : https://prove2.me/submissions/9e73120f-f00b-4664-8d51-d2b5ad530564

import Mathlib
import Definitions.hex_34.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatioInvariant
import Definitions.hex_0d.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PHeckeRatioInvariant
import Theorems.hex_2b.hex_99.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_HeckeRatioInvariant_map_range_succ_eq_cons_65cc08631cf8
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane ModularForm
open scoped MatrixGroups
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioInvariant
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioInvariant
theorem _root_.solution (g : ℕ → ℂ) (m : ℕ) (h : g m = g 0) :
    (Multiset.range m).map (fun a ↦ g (a + 1)) = (Multiset.range m).map g := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [map_range_succ_eq_cons g m, Multiset.range_succ, Multiset.map_cons, h]
end GroundTheory.Heights₂.Heights.ChowlaSelberg.HeckeRatioInvariant
