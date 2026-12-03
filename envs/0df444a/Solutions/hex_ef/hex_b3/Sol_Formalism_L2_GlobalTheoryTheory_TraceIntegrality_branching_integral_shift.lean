-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branching_integral_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:00:12.412831+00:00
-- url     : https://prove2.me/submissions/56871d8d-2273-4dc6-a0d7-c2e3eed21ecc

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_c1.hex_05.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Interlace
import Definitions.hex_ed.hex_dc.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFockbLemmas
import Definitions.hex_60.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingLinkFamilyNormalised
import Theorems.hex_a7.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_shiftW_w
import Theorems.hex_19.hex_fd.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_delSq_shiftW
import Theorems.hex_60.hex_80.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_normFock_shiftW
import Theorems.hex_53.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_sqAct_shiftW
import Theorems.hex_bf.hex_18.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_detPow_blockMat
import Theorems.hex_1d.hex_83.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_normTil_shiftW
import Theorems.hex_66.hex_cb.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_cCap_shift
import Theorems.hex_a3.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_dimV_shift
import Theorems.hex_ce.hex_6f.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branchingDegree_shift
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {n : ℕ} (lt : DomWeight (n + 1)) (sg : DomWeight n) (c : ℤ) (T : ℕ) (hT : 0 < T)
    (G : GL (Fin (n + 1)) ℂ) (hG : (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = scaleMat n T)
    (h : BranchingIntegralAt n lt sg T G) : BranchingIntegralAt n (shiftW lt c) (shiftW sg c) T G := by
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := h
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · rw [delSq_shiftW, delSq_shiftW]
    exact h1
  · rw [delSq_shiftW]
    exact h2
  · rw [delSq_shiftW, delSq_shiftW]
    exact h3
  · intro g H hH f hf
    rw [delSq_shiftW] at hf
    rw [sqAct_shiftW, sqAct_shiftW, LinearMap.map_smul, h4 g H hH f hf, detPow_blockMat g H hH]
  · intro f hf
    rw [delSq_shiftW] at hf
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    have hz : (T : ℝ) ^ c = Real.exp (Real.log T * c) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos hTpos]
    rw [normFock_shiftW, normTil_shiftW lt c T G hG f, shiftW_w, shiftW_w, cCap_shift, dimV_shift,
      branchingDegree_shift, hz]
    have he : Real.exp (-((degP lt sg + c : ℤ) : ℝ) * Real.log T) * Real.exp (Real.log T * c) =
        Real.exp (-(degP lt sg : ℝ) * Real.log T) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    calc (normFock sg (P f) (P f)).re ≤ _ := h5 f hf
      _ = _ := by rw [← he]; ring
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
