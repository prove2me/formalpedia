-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.tE_add_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:59:15.82895+00:00
-- url     : https://prove2.me/submissions/fcf7ba53-d113-4e53-b331-a96c8ccb532f

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add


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
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.FrobeniusOrbits
variable (D : D7)
namespace Formalism.L2.KerInert.MMOnb
theorem _root_.solution (y z z' : D.host.E) :
    ((Algebra.trace D.host.K D.host.E (y * D.host.conj (z + z')) : D.host.K) : D.host.E) =
      (Algebra.trace D.host.K D.host.E (y * D.host.conj z) : D.host.E) +
        (Algebra.trace D.host.K D.host.E (y * D.host.conj z') : D.host.E) := by
  rw [map_add, mul_add, map_add, IntermediateField.coe_add]
end Formalism.L2.KerInert.MMOnb
