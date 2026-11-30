-- Prove2me | solution 1 for GlobalTheory.LBObs.Model.exists_isObU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:46:57.649629+00:00
-- url     : https://prove2.me/submissions/3663e9f3-f722-4888-8114-c840d695a213

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
import Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsObUNeZero
import Theorems.hex_2e.hex_94.Thm_GlobalTheory_LBObs_Model_sig_mem
import Theorems.hex_27.hex_06.Thm_GlobalTheory_LBObs_Model_sig_nat
import Theorems.hex_ab.hex_6f.Thm_GlobalTheory_LBObs_Model_kerQ_nat
import Theorems.hex_45.hex_33.Thm_GlobalTheory_LBObs_Model_sig_surj
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_9c.hex_c6.Thm_GlobalTheory_Obs_Model_exists_isSig
import Theorems.hex_5e.hex_43.Thm_GlobalTheory_Obs_Model_sig_inj
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_WeierstrassCurve_ellPolAV_g
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ellPolAV_g
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.Obs.Model
open GlobalTheory GlobalTheory.LBObs GlobalTheory.LBObs.Model
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
variable {C : Type} [Category.{0} C] {F : C ⥤ CommAlgCat.{0} R₀}
variable (hI : I ^ 2 = 0)
include hI
namespace GlobalTheory.LBObs.Model
theorem _root_.solution (hs : Function.Surjective π) (L : Pre I π F) (hL : L.IsFun) (α : Aug I π R₁)
    {u : ∀ (T T' : C) (_ : T ⟶ T'), (F.obj T')ˣ} (hu : UCoc F u) : ∃ c, IsObU L α u c := by
  choose σ hσ using fun T ↦ exists_isSig hI hs α (L.p T) (L.semi T) (L.surj T) (L.ker T)
  have m := fun T {x y} ↦ mul_eq_zero_of_mem (map_sq hI (L.B T)) (a := x) (b := y)
  have : ∀ T T' (a : T ⟶ T'), ∃ v : (L.B T')ˣ, L.p T' v = u T T' a := fun T T' a ↦ by
    obtain ⟨x, hx⟩ := L.surj T' (u T T' a)
    obtain ⟨y, hy⟩ := L.surj T' ((u T T' a)⁻¹ : (F.obj T')ˣ)
    have k : x * y - 1 ∈ I.map (algebraMap R (L.B T')) := (L.ker T' _).1 (by simp [hx, hy])
    have := m T' k k
    exact ⟨Units.mkOfMulEqOne x (y * (2 - x * y)) (by linear_combination -this), hx⟩
  choose v hv using this
  have : ∀ T T' T'' (a : T ⟶ T') (b : T' ⟶ T''), ∃ y, α.KerQ y ∧ σ T'' y =
      L.ρ b (v T T' a) * v T' T'' b * ((v T T'' (a ≫ b))⁻¹ : (L.B T'')ˣ) - 1 := fun T T' T'' a b ↦
    sig_surj L α T'' (hσ T'') ((L.ker T'' _).1 (by
      have : L.p T'' (v T T'' (a ≫ b)) * L.p T'' ((v T T'' (a ≫ b))⁻¹ : (L.B T'')ˣ) = 1 := by rw [← map_mul]; simp
      rw [map_sub, map_mul, map_mul, L.nat, hv, hv, ← hu a b, ← hv, this, map_one, sub_self]))
  choose z hq hz using this
  have hz' : ∀ T T' T'' (a : T ⟶ T') (b : T' ⟶ T''), L.ρ b (v T T' a) * v T' T'' b =
      (1 + σ T'' (z T T' T'' a b)) * v T T'' (a ≫ b) := fun T T' T'' a b ↦ by rw [hz]; simp
  refine ⟨_, v, σ, ⟨z, fun T T' T'' T''' a b c ↦ ?_⟩, hv, hσ, rfl, fun T T' T'' a b ↦ ⟨hq _ _ _ a b, hz' _ _ _ a b⟩⟩
  haveI := L.smooth T'''
  refine sub_eq_zero.1 (sig_inj α (L.p T''') (L.semi _) (L.surj _) (hσ T''') ?_ ?_)
  · change Algebra.TensorProduct.map α.q (AlgHom.id R₀ _) (extHom R₁ (mp F c) (z T T' T'' a b) + z T T'' T''' (a ≫ b) c -
      (z T T' T''' a (b ≫ c) + z T' T'' T''' b c)) = 0
    rw [map_sub, map_add, map_add, kerQ_nat α c (hq _ _ _ a b), hq, hq, hq]
    simp
  · change σ T''' (extHom R₁ (mp F c) (z T T' T'' a b) + z T T'' T''' (a ≫ b) c -
      (z T T' T''' a (b ≫ c) + z T' T'' T''' b c)) = 0
    have e1 := congrArg (L.ρ c) (hz' _ _ _ a b)
    rw [map_mul, map_mul, map_add, map_one, ← sig_nat L α hσ, ← hL] at e1
    have e2 := hz' _ _ _ (a ≫ b) c
    have e3 := hz' _ _ _ a (b ≫ c)
    have e4 := hz' _ _ _ b c
    rw [Category.assoc] at e2
    have n := fun x y ↦ m T''' (sig_mem L α T''' (hσ T''') x) (sig_mem L α T''' (hσ T''') y)
    have m1 := n (extHom R₁ (mp F c) (z T T' T'' a b)) (z T T'' T''' (a ≫ b) c)
    have m2 := n (z T T' T''' a (b ≫ c)) (z T' T'' T''' b c)
    refine (v T T''' (a ≫ b ≫ c)).mul_left_inj.1 ?_
    rw [map_sub, map_add, map_add]
    generalize σ T''' (extHom R₁ (mp F c) (z T T' T'' a b)) = x1 at *
    generalize σ T''' (z T T'' T''' (a ≫ b) c) = x2 at *
    generalize σ T''' (z T T' T''' a (b ≫ c)) = x3 at *
    generalize σ T''' (z T' T'' T''' b c) = x4 at *
    generalize (v T T''' (a ≫ b ≫ c) : L.B T''') = V at *
    linear_combination -(v T'' T''' c : L.B T''') * e1 - (1 + x1) * e2 + (1 + x4) * e3 +
      L.ρ (b ≫ c) (v T T' a : L.B T') * e4 + V * (m2 - m1)
end GlobalTheory.LBObs.Model
