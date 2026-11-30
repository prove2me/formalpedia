-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.sch_pd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:09:21.112067+00:00
-- url     : https://prove2.me/submissions/a6f9196a-973f-4876-b64e-f2bd92de8e9c

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne
import Theorems.hex_2a.hex_6f.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_sym_of_herm
import Theorems.hex_94.hex_94.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_sch_id
import Theorems.hex_1f.hex_17.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_fin_cons_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
variable {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
theorem _root_.solution (hG : G.PosDef) : (sch G).PosDef := by
  have ha : 0 < G 0 0 := hG.diag_pos
  have hs := hG.isHermitian
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun y hy => ?_
  · ext i j
    simp only [conjTranspose_apply, sch, of_apply, star_trivial]
    rw [sym_of_herm G hs i.succ j.succ, sym_of_herm G hs 0 j.succ, sym_of_herm G hs i.succ 0]
    ring
  · rw [star_trivial]
    have h := hG.dotProduct_mulVec_pos (fin_cons_ne (y0 := -(∑ j, G 0 j.succ * y j) / G 0 0) hy)
    rw [star_trivial, sch_id G hs ha.ne'] at h
    have h0 : -(∑ j, G 0 j.succ * y j) / G 0 0 + (∑ j, G 0 j.succ * y j) / G 0 0 = 0 := by ring
    rw [h0] at h
    simpa using h
end PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
