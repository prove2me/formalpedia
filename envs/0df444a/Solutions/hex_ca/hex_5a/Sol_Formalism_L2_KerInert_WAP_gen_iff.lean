-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.gen_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:57:44.472482+00:00
-- url     : https://prove2.me/submissions/90b725c5-4fed-4672-9a1d-2b52ee6323f3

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
theorem _root_.solution (P : Ideal (𝓞 E)) (hP : P.IsPrime) (s : 𝓞 E) (r : 𝓞 (fixF E)) (hr : phi E r = s * cj E s) :
    (s ∉ P ∧ ∀ t : 𝓞 E, algebraMap (𝓞 E) E t = star (algebraMap (𝓞 E) E s) → t ∉ P) ↔
      r ∉ P.comap (phi E) := by
  have ht : (∀ t : 𝓞 E, algebraMap (𝓞 E) E t = star (algebraMap (𝓞 E) E s) → t ∉ P) ↔ cj E s ∉ P := by
    constructor
    · intro h
      exact h (cj E s) rfl
    · intro h t ht
      have : t = cj E s := RingOfIntegers.ext ht
      rw [this]
      exact h
  rw [ht, Ideal.mem_comap, hr, hP.mul_mem_iff_mem_or_mem, not_or]
end Formalism.L2.KerInert.WAP
