-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.loc_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:49:17.204117+00:00
-- url     : https://prove2.me/submissions/276dce7f-26c0-463d-abd4-01aedc6f65d8

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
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
theorem _root_.solution (v : HeightOneSpectrum (𝓞 (fixF E))) (f : fixF E)
    (hf : algebraMap (fixF E) (v.adicCompletion (fixF E)) f ∈ v.adicCompletionIntegers (fixF E)) :
    ∃ a s : 𝓞 (fixF E), s ∉ v.asIdeal ∧
      f * algebraMap (𝓞 (fixF E)) (fixF E) s = algebraMap (𝓞 (fixF E)) (fixF E) a := by
  have h1 : v.valuation (fixF E) f ≤ 1 := by
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hf
  have h2 : f ∈ (v.valuation (fixF E)).valuationSubring := h1
  rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at h2
  obtain ⟨a, s, hs, hx⟩ := h2
  have hs1 : s ∉ v.asIdeal := hs
  refine ⟨a, s, hs1, ?_⟩
  have hs' : s ≠ 0 := fun h => hs1 (h ▸ v.asIdeal.zero_mem)
  have hs0 : algebraMap (𝓞 (fixF E)) (fixF E) s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 (fixF E)) (fixF E))).mpr hs'
  rw [hx, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
end Formalism.L2.KerInert.WAP
