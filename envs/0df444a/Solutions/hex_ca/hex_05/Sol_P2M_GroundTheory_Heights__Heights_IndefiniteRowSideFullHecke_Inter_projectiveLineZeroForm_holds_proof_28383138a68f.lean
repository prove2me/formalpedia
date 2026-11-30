-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_projectiveLineZeroForm_holds_proof_28383138a68f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:46:24.316171+00:00
-- url     : https://prove2.me/submissions/9adcc473-62e3-47ed-91c1-f4135cdc4c1d

import Mathlib
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_1c.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsSide
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_45.hex_f3.Thm_ReciprocityTheory_AnForm_M_poincareLelong
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open ReciprocityTheory.AnForm.M
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace projectiveLineZeroForm_holds
theorem _root_.solution : projectiveLineZeroForm_holds.Statement := by
  intro e X _ _ _ A L s W B hL hs hSNC hB v hv Φ hΦ
  have h := poincareLelong A L s ![1] ![W]
    (Fin.cons B (fun i => i.elim0) : ∀ k, FinHolAtlas e ((![W] : Fin 1 → Set X) k))
    hL hs hSNC (Fin.cons hB (fun i => i.elim0)) v hv Φ hΦ
  rw [Fin.sum_univ_one] at h
  have h1 : (((![1] : Fin 1 → ℕ) 0 : ℕ) : ℝ) = 1 := by simp
  rw [h1, one_mul] at h
  exact h
end projectiveLineZeroForm_holds
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
