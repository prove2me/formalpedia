-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.fracSub_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:12:03.139782+00:00
-- url     : https://prove2.me/submissions/2e99c352-58ec-4cb3-b52f-70b713127fd2

import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (O : Type*) [CommRing O] [IsDomain O] {σ : Type*}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution : fracSub O (⊤ : Submodule O (MvPolynomial σ O)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  refine MvPolynomial.induction_on' (P := fun y => y ∈ fracSub O (⊤ : Submodule O (MvPolynomial σ O))) y ?_ ?_
  · intro u c
    obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := O) c
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hd1 : algebraMap O (KK O) d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O (KK O))).2 hd0
    have h3 : algebraMap O (KK O) d * (algebraMap O (KK O) n / algebraMap O (KK O) d) = algebraMap O (KK O) n := by
      field_simp
    refine ⟨d, hd0, monomial u n, Submodule.mem_top, ?_⟩
    rw [MvPolynomial.map_monomial, MvPolynomial.smul_monomial, smul_eq_mul, h3]
  · intro p q hp hq
    exact Submodule.add_mem _ hp hq
end Formalism.MainNotions.LemmaBAlt
