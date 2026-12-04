-- Prove2me | solution 1 for GlobalTheory.VolPoly.eval_eq_of_ample
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:29:35.705482+00:00
-- url     : https://prove2.me/submissions/0a9a36dc-228d-42cd-81c6-b7a13f3330ec

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EventuallySectionAndRelAmplePowDivStatement
import Definitions.hex_0c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsGrowthBasicPropertiesAbelianVarietyStatement
import Definitions.hex_0b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolarizedAbelianAmpleExistsPositiveVolumeStatement
import Definitions.hex_37.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomogeneousVolumeVeryAmpleProductsStatement
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinAffineCover
import Definitions.hex_08.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomogeneousPolynomialVolumePullbackCombina
import Theorems.hex_ca.hex_2d.Thm_GlobalTheory_VolPoly_cast_eval
import Theorems.hex_00.hex_72.Thm_GlobalTheory_VolPoly_eval_shift
import Theorems.hex_bc.hex_82.Thm_GlobalTheory_VolPoly_squeeze
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open GlobalTheory GlobalTheory.VolPoly
open Filter Topology MvPolynomial
variable {I κ : Type} [Fintype I] [Fintype κ]
variable {g : ℕ} {V : (I → ℤ) → ℝ → Prop} {Am VA Eff : (I → ℤ) → Prop}
omit [Fintype I]
namespace GlobalTheory.VolPoly
theorem _root_.solution
    (dom : ∀ x y, Am x → ∀ᶠ t : ℕ in atTop, Eff (t • x - y) ∧ Am (t • x - y))
    (va : ∀ x, Am x → ∃ d : ℕ, 1 ≤ d ∧ VA (d • x))
    (uniq : ∀ x δ δ', V x δ → V x δ' → δ = δ')
    (mono : ∀ x x' δ δ', Eff (x' - x) → V x δ → V x' δ' → δ ≤ δ')
    (pow : ∀ x δ (a : ℕ), 1 ≤ a → V x δ → V (a • x) ((a : ℝ) ^ g * δ))
    (poly : ∀ η : Option κ → I → ℤ, (∀ k, VA (η k)) → ∃ Φ : MvPolynomial (Option κ) ℚ,
      ∀ n : Option κ → ℕ, (∀ k, 1 ≤ n k) → V (∑ k, (n k : ℤ) • η k) ((eval (fun k => (n k : ℚ)) Φ : ℚ) : ℝ))
    {η : κ → I → ℤ} (hη : ∀ k, VA (η k)) {Φ : MvPolynomial κ ℚ} (hΦ : Φ.IsHomogeneous g)
    (hV : ∀ n : κ → ℕ, (∀ k, 1 ≤ n k) → V (∑ k, (n k : ℤ) • η k) ((eval (fun k => (n k : ℚ)) Φ : ℚ) : ℝ))
    {ε : I → ℤ} (hε : Am ε) {δ : ℝ} (hδ : V ε δ) {N : ℕ} (hN : 1 ≤ N) {m : κ → ℤ}
    (hm : N • ε = ∑ k, m k • η k) : ((eval (fun k => (m k : ℚ)) Φ : ℚ) : ℝ) = (N : ℝ) ^ g * δ := by
  obtain ⟨d, hd, hva⟩ := va ε hε
  obtain ⟨Ψ, hΨ⟩ := poly (fun o => Option.elim o (d • ε) η) (by rintro (_ | k); exacts [hva, hη k])
  have hΨ' : ∀ a t : ℕ, 1 ≤ a → 1 ≤ t → V ((a * d * N) • ε + t • ∑ k, η k)
      ((eval (fun o => Option.elim o ((a * N : ℕ) : ℚ) fun _ => (t : ℚ)) Ψ : ℚ) : ℝ) := fun a t ha ht => by
    have := hΨ (fun o => Option.elim o (a * N) fun _ => t) (by rintro (_ | k); exacts [Nat.mul_pos ha hN, ht])
    convert this using 1
    · rw [Fintype.sum_option, Finset.smul_sum]
      simp only [Option.elim, natCast_zsmul, smul_smul]
      rw [mul_right_comm]
    · refine congrArg (fun x => ((eval x Ψ : ℚ) : ℝ)) (funext ?_)
      rintro (_ | k) <;> rfl
  have hsh : ∀ a : ℕ, 1 ≤ a → V ((a * d * N) • ε + ∑ k, η k)
      ((eval (fun k => ((a * d * m k : ℤ) : ℚ) + 1) Φ : ℚ) : ℝ) := fun a ha => by
    have h₁ := hΨ' a 1 ha le_rfl
    rw [one_smul, Nat.cast_one, eval_shift Ψ Φ _ (fun k => ((a * d * m k : ℤ) : ℚ))] at h₁
    · exact h₁
    have ev : ∀ᶠ t : ℕ in atTop, ∀ k, 1 ≤ a * d * m k + (t : ℤ) := eventually_all.2 fun k =>
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    filter_upwards [ev, eventually_ge_atTop 1] with t ht ht₁
    have hn : ∀ k, (((a * d * m k + (t : ℤ)).toNat : ℕ) : ℤ) = a * d * m k + t := fun k =>
      Int.toNat_of_nonneg (zero_le_one.trans (ht k))
    have h₂ := hV (fun k => (a * d * m k + (t : ℤ)).toNat) fun k => by have := hn k; have := ht k; omega
    have e₁ : ∑ k, (((a * d * m k + (t : ℤ)).toNat : ℕ) : ℤ) • η k = (a * d * N) • ε + t • ∑ k, η k := by
      rw [mul_smul, hm, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hn, add_smul, natCast_zsmul, ← natCast_zsmul (m k • η k), smul_smul, Nat.cast_mul]
    have e₂ : (fun k => (((a * d * m k + (t : ℤ)).toNat : ℕ) : ℚ)) = fun k => ((a * d * m k : ℤ) : ℚ) + t :=
      funext fun k => by exact_mod_cast congrArg (Int.cast : ℤ → ℚ) (hn k)
    rw [e₁, e₂] at h₂
    exact_mod_cast uniq _ _ _ (hΨ' a t ha ht₁) h₂
  obtain ⟨c, ⟨hc₁, -⟩, hc₂, -⟩ := ((dom ε (∑ k, η k) hε).and (dom ε (-∑ k, η k) hε)).exists
  rw [cast_eval]
  refine squeeze (hΦ.map _) _ N c δ d hd ?_
  filter_upwards [eventually_ge_atTop (c + 1)] with a ha
  have ha₁ : 1 ≤ a := by omega
  have hle : a ≤ a * d * N := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hd hN)
  obtain ⟨u, hu⟩ : ∃ u, a * d * N = u + c := ⟨a * d * N - c, by omega⟩
  have h₀ := hsh a ha₁
  rw [cast_eval] at h₀
  push_cast at h₀ ⊢
  have hu' : (a : ℝ) * d * N - c = u := by
    have : ((a * d * N : ℕ) : ℝ) = ((u + c : ℕ) : ℝ) := by rw [hu]
    push_cast at this; linarith
  constructor
  · rw [hu']
    refine mono _ _ _ _ ?_ (pow ε δ u (by omega) hδ) h₀
    convert hc₂ using 1
    rw [hu, add_smul]; abel
  · have := mono _ _ _ _ ?_ h₀ (pow ε δ (a * d * N + c) (by omega) hδ)
    · push_cast at this; exact this
    convert hc₁ using 1
    rw [add_smul]; abel
end GlobalTheory.VolPoly
