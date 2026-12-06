-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.CG.InfiniteConvergence.coeff_Xm_pow
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T03:13:51.868319+00:00
-- url     : https://prove2.me/submissions/12920f93-859a-42bf-9f5d-a3507f918b66

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_19.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_NatDegreeDefectGelf
import Definitions.hex_23.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PInfConv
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
theorem solution (m j : ℕ) : ((X - Polynomial.C (m : ℂ)) ^ j).coeff j = 1 := by
  have h := (Polynomial.monic_X_sub_C (m : ℂ)).pow j
  have hd : ((X - Polynomial.C (m : ℂ)) ^ j).natDegree = j := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have := h.coeff_natDegree
  rwa [hd] at this
