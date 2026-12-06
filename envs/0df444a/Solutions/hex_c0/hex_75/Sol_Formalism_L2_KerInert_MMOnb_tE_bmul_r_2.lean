-- Prove2me | solution 2 for Formalism.L2.KerInert.MMOnb.tE_bmul_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:47:29.25473+00:00
-- url     : https://prove2.me/submissions/3e1e860c-7a7e-44df-8fd7-ee03354c82a8

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_71.hex_00.Thm_Formalism_L2_KerInert_MMOnb_tE_mul_r
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_e0.hex_d7.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_bE_mem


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
theorem _root_.solution (D : D7) (y z : D.host.E) :
    ((Algebra.trace D.host.K D.host.E (y * D.host.conj (D.host.sqd * z)) : D.host.K) : D.host.E) =
      D.host.conj (D.host.sqd) * (Algebra.trace D.host.K D.host.E (y * D.host.conj z) : D.host.E) :=
  tE_mul_r D ⟨D.host.sqd, FL.bE_mem D⟩ y z
end Formalism.L2.KerInert.MMOnb
