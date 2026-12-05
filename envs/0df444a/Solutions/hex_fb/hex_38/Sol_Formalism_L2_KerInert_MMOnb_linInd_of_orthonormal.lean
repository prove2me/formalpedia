-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.linInd_of_orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:30:16.491606+00:00
-- url     : https://prove2.me/submissions/6bda3f7b-200a-4ab9-a3d7-060972013291

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_28.hex_a2.Thm_Formalism_L2_KerInert_MMOnb_hYY_smul_left
import Theorems.hex_d9.hex_66.Thm_Formalism_L2_KerInert_MMOnb_hYY_sum_left
import Theorems.hex_fd.hex_fe.Thm_Formalism_L2_KerInert_MMOnb_hYY_zero_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
theorem solution {N N' r : ℕ} (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (hb : Orthonormal D b) :
    LinearIndependent D.host.K b := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have e := congrArg (fun z => hYY D z (b j)) hg
  rw [hYY_sum_left, hYY_zero_left] at e
  simp only [hYY_smul_left] at e
  rw [Finset.sum_congr rfl (fun x _ => by rw [hb x j])] at e
  simpa using e
