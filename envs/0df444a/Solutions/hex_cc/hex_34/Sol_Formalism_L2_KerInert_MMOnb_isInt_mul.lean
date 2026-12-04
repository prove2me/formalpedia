-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.isInt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:42:15.368547+00:00
-- url     : https://prove2.me/submissions/dc325b25-1081-4c7b-8a8a-17c94ef8aac4

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour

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
theorem _root_.solution {x y : D.host.E} (hx : IsInt (D := D) x) (hy : IsInt (D := D) y) : IsInt (D := D) (x * y) := by
  have := Submodule.mul_mem_mul hx hy
  rwa [one_mul] at this
end Formalism.L2.KerInert.MMOnb
