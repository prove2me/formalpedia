-- Prove2me | solution 1 for Formalism.L2.KerInert.K2.kernel_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:27:17.030428+00:00
-- url     : https://prove2.me/submissions/09b5afcd-7144-4f15-9e9d-3f591f9836a4

import Definitions.hex_01.hex_c5.Def_Formalism_LocalToGlobal_InertKernelTheory_K2OfAgreements
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_6d.hex_47.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelNonzeroUnit
import Theorems.hex_a8.hex_3a.Thm_Formalism_L2_KerInert_K2_eS_ne_zero
import Theorems.hex_d3.hex_85.Thm_Formalism_L2_KerInert_K2_eT_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.K2
variable {p : ℕ} [Fact p.Prime] {X : Sys p}
namespace Formalism.L2.KerInert.K2
theorem _root_.solution : KerOfSmul := by
  intro p _ X Y j La La' f h G
  have hne : Y.eS j La * (Y.eT j La')⁻¹ ≠ 0 :=
    mul_ne_zero (eS_ne_zero Y j La) (inv_ne_zero (eT_ne_zero Y j La'))
  unfold Pend.ker Pend.kerF
  rw [h, map_smul, smul_smul, mul_inv_cancel₀ hne, one_smul]
end Formalism.L2.KerInert.K2
