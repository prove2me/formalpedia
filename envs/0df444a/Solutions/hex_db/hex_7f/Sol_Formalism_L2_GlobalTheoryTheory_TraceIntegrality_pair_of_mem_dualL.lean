-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.pair_of_mem_dualL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:38:09.661748+00:00
-- url     : https://prove2.me/submissions/2fad6eb2-414e-4e6e-8439-8da6800ee637

import Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieInt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_77.hex_dc.Thm_Formalism_UG_P_csScale_hform_add_right
import Theorems.hex_10.hex_a1.Thm_Formalism_UG_P_csScale_hform_smul_right
import Theorems.hex_cd.hex_fd.Thm_Formalism_UG_P_csScale_hform_zero_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.UG IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) (S : Formalism.BasicNotions.HSpace E)
    (Λ : Submodule (𝓞 E) (Fin S.rank → E)) {b : Fin S.rank → E} (hb : b ∈ Formalism.L2.Herm.dualL hc S Λ) :
    ∀ a ∈ Λ, hform (hc.sig : E →+* E) S.gram a b ∈ (algebraMap (𝓞 E) E).range := by
  intro a ha
  unfold Formalism.L2.Herm.dualL at hb
  induction hb using Submodule.span_induction with
  | mem b hb => exact hb a ha
  | zero => rw [Formalism.UG.P.csScale_hform_zero_right]; exact zero_mem _
  | add b b' _ _ h h' => rw [Formalism.UG.P.csScale_hform_add_right]; exact add_mem h h'
  | smul r b _ h =>
    rw [← algebraMap_smul E r b, Formalism.UG.P.csScale_hform_smul_right]
    exact mul_mem ⟨r, rfl⟩ h
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
