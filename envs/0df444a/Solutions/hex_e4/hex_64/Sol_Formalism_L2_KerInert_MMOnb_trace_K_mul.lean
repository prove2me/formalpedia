-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.trace_K_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:21:21.415881+00:00
-- url     : https://prove2.me/submissions/73b76ff9-7286-4b57-90ae-09d062a64ee0

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
namespace Formalism.L2.KerInert.MMOnb
theorem _root_.solution (D : D7) (κ : D.host.K) (z : D.host.E) :
    Algebra.trace D.host.K D.host.E ((κ : D.host.E) * z) = κ * Algebra.trace D.host.K D.host.E z := by
  rw [show (κ : D.host.E) = algebraMap D.host.K D.host.E κ from rfl, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
end Formalism.L2.KerInert.MMOnb
