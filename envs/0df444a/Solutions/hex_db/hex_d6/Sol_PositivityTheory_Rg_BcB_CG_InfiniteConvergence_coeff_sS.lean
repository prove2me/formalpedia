-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.InfiniteConvergence.coeff_sS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:21:21.315827+00:00
-- url     : https://prove2.me/submissions/71b7fb27-de5d-4f59-b6a4-7328ccac793a

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_19.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_NatDegreeDefectGelf
import Definitions.hex_23.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PInfConv
import Theorems.hex_ba.hex_11.Thm_PositivityTheory_Rg_BcB_CG_InfiniteConvergence_natDegree_Xm_pow
import Theorems.hex_d9.hex_5d.Thm_PositivityTheory_Rg_BcB_CG_InfiniteConvergence_coeff_Xm_pow
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset Filter Topology
open PositivityTheory.RgBcC.Bridge
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.InfiniteConvergence
namespace PositivityTheory.Rg.BcB.CG.InfiniteConvergence
theorem _root_.solution (t : ℕ → ℂ) (m N : ℕ) : (sS t m N).coeff N = t 0 := by
  rw [sS, sum_range_succ', coeff_add, finsetSum_coeff, sum_eq_zero]
  · rw [zero_add, coeff_C_mul, Nat.sub_zero, coeff_Xm_pow, pow_zero, one_mul, mul_one]
  · intro k hk
    have := mem_range.mp hk
    apply coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
    rw [natDegree_Xm_pow]; omega
end PositivityTheory.Rg.BcB.CG.InfiniteConvergence
