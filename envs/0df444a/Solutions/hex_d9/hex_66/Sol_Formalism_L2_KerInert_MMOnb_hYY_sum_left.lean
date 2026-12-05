-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.hYY_sum_left
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:42:05.007753+00:00
-- url     : https://prove2.me/submissions/92c42ffe-2216-47a4-8a36-622fe36698da

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_cd.hex_c1.Thm_Formalism_L2_KerInert_MMOnb_hYY_add_left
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
theorem solution {N N' : ℕ} {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin N') (Fin N) D.host.E)
    (y : Matrix (Fin N') (Fin N) D.host.E) : hYY D (∑ i ∈ s, f i) y = ∑ i ∈ s, hYY D (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hYY_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hYY_add_left, ih]
