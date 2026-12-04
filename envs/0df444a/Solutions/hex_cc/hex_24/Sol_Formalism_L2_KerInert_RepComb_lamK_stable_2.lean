-- Prove2me | solution 2 for Formalism.L2.KerInert.RepComb.lamK_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:03:50.613486+00:00
-- url     : https://prove2.me/submissions/8901165a-00b0-46ae-afbb-f5614d970628

import Definitions.hex_bb.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepComb
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_2e.hex_4f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ExistsIntegralMulOrderElement
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Theorems.hex_e8.hex_60.Thm_Formalism_L2_KerInert_RepComb_embH_smulO
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_83.hex_18.Thm_PI_KLW_Unimod_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepComb
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {a b : ℕ}
namespace Formalism.L2.KerInert.RepComb
theorem _root_.solution (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (N : Submodule (𝓞 D.host.E) (Formalism.L2.Col.Sp D.host.E a))
    (N' : Submodule (𝓞 D.host.E) (Formalism.L2.Col.Sp D.host.E b)) (r : 𝓞 D.host.E) {v : TaylorLogMetric.VC D a b}
    (hv : v ∈ lamK cc δ N N') : KS.opM (r : D.host.E) v ∈ lamK cc δ N N' := by
  obtain ⟨z, hz, rfl⟩ := hv
  exact ⟨r • z, Submodule.smul_mem _ r hz, embH_smulO δ r z⟩
end Formalism.L2.KerInert.RepComb
