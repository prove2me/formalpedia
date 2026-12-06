-- Prove2me | solution 2 for Formalism.L2.KerInert.MMOnb.lamC_phi_K_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:46:25.263481+00:00
-- url     : https://prove2.me/submissions/b97ffb87-84f4-4071-8f51-b460990158ad

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_b7.hex_41.Thm_Formalism_L2_KerInert_MMOnb_lamC_zero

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
namespace Formalism.L2.KerInert.MMOnb
theorem _root_.solution {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) :
    lamC lam (D.host.φ₀ (((0 : D.host.K) : D.host.E))) = 0 := by
  rw [IntermediateField.coe_zero, map_zero, lamC_zero]
end Formalism.L2.KerInert.MMOnb
