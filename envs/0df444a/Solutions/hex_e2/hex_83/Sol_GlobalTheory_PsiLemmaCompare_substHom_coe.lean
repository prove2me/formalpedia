-- Prove2me | solution 1 for GlobalTheory.PsiLemmaCompare.substHom_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:12:06.348922+00:00
-- url     : https://prove2.me/submissions/696f5f1e-86a5-41d6-9299-2f476be2127c

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiLemmaCompare
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.IndefiniteRowSideFullHecke
variable {k : Type} [Field k]
namespace GlobalTheory.PsiLemmaCompare
theorem _root_.solution (f : k⟦X⟧) (h0 : PowerSeries.constantCoeff f = 0) (h1 : f ≠ 0) (a : k⟦X⟧) :
    substHom f h0 h1 (a : k⸨X⸩) = ((a.subst f : k⟦X⟧) : k⸨X⸩) := by
  have := IsLocalization.lift_eq (S := k⸨X⸩) (M := Submonoid.powers (PowerSeries.X : k⟦X⟧))
    (g := (HahnSeries.ofPowerSeries ℤ k).comp
      (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' h0) : k⟦X⟧ →ₐ[k] k⟦X⟧).toRingHom)
    (by
      rintro ⟨_, n, rfl⟩
      refine IsUnit.mk0 _ ?_
      simp only [map_pow]
      refine pow_ne_zero _ ?_
      simpa [PowerSeries.substAlgHom_X] using coe_ne h1) a
  refine this.trans ?_
  simp [PowerSeries.coe_substAlgHom]
end GlobalTheory.PsiLemmaCompare
