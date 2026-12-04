-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.mul_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:04:45.229509+00:00
-- url     : https://prove2.me/submissions/b17f1cb6-e832-4dfb-b7f4-17d83caee350

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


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
variable {v : HeightOneSpectrum (𝓞 (fixF E))}
namespace Formalism.L2.KerInert.WAP
theorem _root_.solution {s t : 𝓞 (fixF E)} (hs : s ∉ v.asIdeal) (ht : t ∉ v.asIdeal) : s * t ∉ v.asIdeal :=
  fun h => (v.isPrime.mem_or_mem h).elim hs ht
end Formalism.L2.KerInert.WAP
