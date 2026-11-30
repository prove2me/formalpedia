-- Prove2me | solution 1 for UnitaryThetaMoves.zpow_eq_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:36:06.32256+00:00
-- url     : https://prove2.me/submissions/5f53dc27-f864-451a-8cb0-0b0a38b30c9c

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
open scoped Matrix
namespace UnitaryThetaMoves
theorem _root_.solution {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] (ϖ : O) (hϖ : Irreducible ϖ) (m : ℤ) (U : Oˣ)
    (h : algebraMap O K ϖ ^ m = algebraMap O K (U : O)) : m = 0 := by
  have hinj := IsFractionRing.injective O K
  have key : ∀ (j : ℕ) (V : Oˣ), algebraMap O K ϖ ^ j = algebraMap O K (V : O) → j = 0 := by
    intro j V hj
    by_contra hj0
    have h1 : ϖ ^ j = (V : O) := hinj (by rw [map_pow]; exact hj)
    have h2 : IsUnit (ϖ ^ j) := by rw [h1]; exact V.isUnit
    exact hϖ.1 ((isUnit_pow_iff hj0).1 h2)
  rcases Int.eq_nat_or_neg m with ⟨j, rfl | rfl⟩
  · rw [zpow_natCast] at h
    simp [key j U h]
  · rw [zpow_neg, zpow_natCast, inv_eq_iff_eq_inv, ← map_units_inv (algebraMap O K)] at h
    simp [key j _ h]
end UnitaryThetaMoves
