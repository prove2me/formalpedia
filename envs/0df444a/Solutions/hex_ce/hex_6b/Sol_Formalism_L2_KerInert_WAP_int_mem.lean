-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.int_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:57:47.958492+00:00
-- url     : https://prove2.me/submissions/e9ed0199-6e09-4a04-8de9-f9075f7eb623

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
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
open NumberField IsDedekindDomain TensorProduct Matrix
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.WAP
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.KerInert.WAP
theorem _root_.solution (v : HeightOneSpectrum (𝓞 (fixF E))) (r : 𝓞 (fixF E)) :
    algebraMap (fixF E) (v.adicCompletion (fixF E)) (algebraMap (𝓞 (fixF E)) (fixF E) r) ∈
      v.adicCompletionIntegers (fixF E) := by
  show Valued.v ((algebraMap (𝓞 (fixF E)) (fixF E) r : fixF E) : v.adicCompletion (fixF E)) ≤ 1
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact v.valuation_le_one r
end Formalism.L2.KerInert.WAP
