-- Prove2me | solution 1 for Formalism.L2.KerInert.FrLocB.Sp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:27:42.053105+00:00
-- url     : https://prove2.me/submissions/00934179-dd34-4c3d-bd72-b3ca63b8f287

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.FrLocB
open NumberField
variable {K : Type*} [Field K] [NumberField K]
attribute [local instance] spanPrime
namespace Formalism.L2.KerInert.FrLocB
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] : Sp K p ≤ nonZeroDivisors (𝓞 K) := by
  rintro _ ⟨x, hx, rfl⟩
  apply mem_nonZeroDivisors_of_ne_zero
  intro h
  apply hx
  have hx0 : x = 0 := (algebraMap ℤ (𝓞 K)).injective_int (h.trans (map_zero _).symm)
  rw [hx0]
  exact Ideal.zero_mem _
end Formalism.L2.KerInert.FrLocB
