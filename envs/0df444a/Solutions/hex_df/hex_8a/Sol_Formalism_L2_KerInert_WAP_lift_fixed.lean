-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.lift_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:50:34.939716+00:00
-- url     : https://prove2.me/submissions/1b0ce519-9ef3-488a-ab61-a7cbc765dff8

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct Matrix
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.WAP
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.KerInert.WAP
theorem _root_.solution (w : 𝓞 E) (hw : star (w : E) = w) : ∃ r : 𝓞 (fixF E), phi E r = w := by
  let f : fixF E := ⟨(w : E), hw⟩
  have hf : IsIntegral ℤ f := by
    have hinj : Function.Injective ((algebraMap (fixF E) E).toIntAlgHom) := (algebraMap (fixF E) E).injective
    rw [← isIntegral_algHom_iff _ hinj]
    exact w.2
  refine ⟨⟨f, hf⟩, ?_⟩
  exact RingOfIntegers.ext rfl
end Formalism.L2.KerInert.WAP
