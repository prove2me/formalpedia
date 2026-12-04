-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.trace_natCast_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:21:58.773803+00:00
-- url     : https://prove2.me/submissions/f0e3039f-1cf2-4bb0-badf-8abaaddb1c8f

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast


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
theorem _root_.solution (s : ℕ) (z : D.host.E) :
    Algebra.trace D.host.K D.host.E ((s : D.host.E) * z) = (s : D.host.K) * Algebra.trace D.host.K D.host.E z := by
  rw [← map_natCast (algebraMap D.host.K D.host.E) s, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
end Formalism.L2.KerInert.MMOnb
