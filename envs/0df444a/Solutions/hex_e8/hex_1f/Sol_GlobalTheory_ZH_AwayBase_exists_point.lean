-- Prove2me | solution 1 for GlobalTheory.ZH.AwayBase.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:10:22.166321+00:00
-- url     : https://prove2.me/submissions/5ba361bb-5bf4-4fee-a8a4-b50c35913eda

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_0d.hex_03.Thm_GlobalTheory_ZH_norm_natCast_padicAlgCl_of_coprime
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_06.hex_f8.Thm_GlobalTheory_ZH_mem_OO_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
open NumberField
variable (K : Type) [Field K] [NumberField K] (n : ℕ)
namespace GlobalTheory.ZH
namespace AwayBase
theorem _root_.solution (p : ℕ) [Fact p.Prime] (hp : p.Coprime n) :
    ∃ φ : AwayBase K n →+* PadicAlgCl p, (∀ a, ‖φ a‖ ≤ 1) ∧ Function.Injective φ := by
  have hn := norm_natCast_padicAlgCl_of_coprime p hp
  let σ : K →ₐ[ℚ] PadicAlgCl p := IsAlgClosed.lift
  let ψ : 𝓞 K →+* PadicAlgCl p := σ.toRingHom.comp (algebraMap _ _)
  have hψ : ∀ a, ‖ψ a‖ ≤ 1 := fun a => by
    have h1 : IsIntegral ℤ (ψ a) := (RingOfIntegers.isIntegral a).map ψ.toIntAlgHom
    have h2 : IsIntegral (OO p) (ψ a) := h1.tower_top
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
    exact hb ▸ (mem_OO_iff _).1 b.2
  have hu : IsUnit (ψ n) := by
    rw [map_natCast]
    exact isUnit_iff_ne_zero.2 (norm_pos_iff.1 (hn ▸ one_pos))
  refine ⟨IsLocalization.Away.lift (n : 𝓞 K) hu, fun a => ?_, (injective_iff_map_eq_zero _).2 fun a ha => ?_⟩
  · obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj (n : 𝓞 K) a
    have h := congrArg (fun x => ‖IsLocalization.Away.lift (n : 𝓞 K) hu x‖) hb
    simp only [map_mul, map_pow, IsLocalization.Away.lift_eq, norm_mul, norm_pow] at h
    rw [map_natCast ψ, hn, one_pow, _root_.mul_one] at h
    exact h ▸ hψ b
  · obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj (n : 𝓞 K) a
    have h := congrArg (IsLocalization.Away.lift (n : 𝓞 K) hu) hb
    rw [map_mul, ha, zero_mul, IsLocalization.Away.lift_eq] at h
    have hψi : Function.Injective ψ := σ.toRingHom.injective.comp RingOfIntegers.coe_injective
    rw [(map_eq_zero_iff ψ hψi).1 h.symm, map_zero] at hb
    exact ((IsLocalization.Away.algebraMap_isUnit (n : 𝓞 K)).pow k).mul_left_eq_zero.1 hb
end AwayBase
end GlobalTheory.ZH
