-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.exists_int_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:49:00.710009+00:00
-- url     : https://prove2.me/submissions/14331dd8-88fa-478e-8de2-dbf0e30a881a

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
variable {v : HeightOneSpectrum (𝓞 (fixF E))}
namespace Formalism.L2.KerInert.WAP
theorem _root_.solution (s : Finset E) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ x ∈ s, ∃ a : 𝓞 E, algebraMap (𝓞 E) E a = (c : E) * x := by
  obtain ⟨y, hy, h⟩ := exists_integral_multiples ℤ ℚ s
  refine ⟨y, hy, fun x hx => ⟨⟨y • x, (mem_integralClosure_iff ℤ E).mpr (h x hx)⟩, ?_⟩⟩
  show (y • x : E) = (y : E) * x
  exact zsmul_eq_mul _ _
end Formalism.L2.KerInert.WAP
