-- Prove2me | solution 1 for GlobalTheory.PureTypeModel.exists_period_both_types
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:08.471731+00:00
-- url     : https://prove2.me/submissions/bd880b49-ece2-4692-b50c-bd2ce6950fa0

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
import Theorems.hex_80.hex_57.Thm_GlobalTheory_PureTypeModel_exists_isTypeFn
import Theorems.hex_ee.hex_d3.Thm_GlobalTheory_PureTypeModel_isPeriod_of_coord
import Theorems.hex_47.hex_8d.Thm_GlobalTheory_PureTypeModel_scale_tmul
import Theorems.hex_5e.hex_db.Thm_GlobalTheory_PureTypeModel_scale_scale
import Theorems.hex_54.hex_a8.Thm_GlobalTheory_PureTypeModel_form_scale
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_cf.hex_c3.Thm_GlobalTheory_HostModel_hypJ_inl
import Theorems.hex_c2.hex_f8.Thm_GlobalTheory_PeriodNonempty_exists_diag_real
import Theorems.hex_78.hex_81.Thm_GlobalTheory_PeriodNonempty_sum_type
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PureTypeModel
open PureType
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
open HostModel PeriodNonempty
open scoped TensorProduct
namespace GlobalTheory.PureTypeModel
theorem _root_.solution (H : Host E) : ∃ (g : ℕ) (ty : Fin g → (E →+* ℂ))
    (Pe : (hypDatum H).La →+ (Fin g → ℂ)) (hP : IsPeriod (hypDatum H) ty Pe), IsTypeFn H 1 1 ty ∧
    ∀ ε : ℤˣ, lat hP (((ε : ℤ) : ℂ) * H.rt0) ≠ ⊥ := by
  obtain ⟨g, ty, hty⟩ := exists_isTypeFn H 1 1
  let ρ₀ : 𝓞 E →+* Module.End ℤ (HypLattice H) :=
    (Algebra.lsmul ℤ ℤ (HypLattice H) : 𝓞 E →ₐ[ℤ] Module.End ℤ (HypLattice H))
  let ρ : 𝓞 E →+* Module.End ℝ (ℝ ⊗[ℤ] HypLattice H) :=
    (Module.End.baseChangeHom ℤ ℝ (HypLattice H) : Module.End ℤ _ →+* Module.End ℝ (ℝ ⊗[ℤ] HypLattice H)).comp ρ₀
  have hρ : ∀ a x, ρ a (1 ⊗ₜ x) = 1 ⊗ₜ (a • x) := fun a x => rfl
  obtain ⟨e, heJ, heρ⟩ := exists_diag_real (hypJ H) (hypJ_hypJ H) ρ ty (fun a => by
    have ht := sum_type H hty (a : E)
    simp only [Nat.cast_one, _root_.one_mul, sum_add_conj_eq_trace] at ht
    refine ⟨hypJ_comm H a _ (hρ a), ?_, ?_⟩
    · rw [trace_of_smul H a _ (hρ a), ht, Complex.intCast_re]
    · rw [trace_hypJ_comp H a _ (hρ a), ht, Complex.intCast_im, mul_zero])
  have hd : (0 : ℝ) < H.d := Nat.cast_pos.2 H.d_prime.pos
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, s ≠ 0 ∧ s ^ 4 = H.d := ⟨√(√H.d), by positivity, by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt hd.le]⟩
  have h₁ := mul_inv_cancel₀ hs0
  have h₂ := inv_mul_cancel₀ hs0
  let T : (ℝ ⊗[ℤ] HypLattice H) ≃ₗ[ℝ] (ℝ ⊗[ℤ] HypLattice H) := LinearEquiv.ofLinear (scale H s s⁻¹) (scale H s⁻¹ s)
    (LinearMap.ext (scale_scale h₁)) (LinearMap.ext (scale_scale h₂))
  have hT : ∀ x, T x = scale H s s⁻¹ x := fun _ => rfl
  have he : ∀ (a : 𝓞 E) (x : HypLattice H) i, e (1 ⊗ₜ (a • x)) i = ty i (a : E) * e (1 ⊗ₜ x) i := fun a x i => by
    rw [← hρ, heρ]
  obtain ⟨P, hP, hPe⟩ := isPeriod_of_coord (hypDatum H) ty (scale H s⁻¹ s ∘ₗ hypJ H ∘ₗ scale H s s⁻¹)
    (fun x y => by
      simp only [LinearMap.comp_apply]
      exact (form_scale h₂ _ _).trans ((hypForm_hypJ_hypJ H _ _).trans (form_scale h₁ _ _)))
    (fun x hx => by
      have h := hypForm_hypJ_pos H (T x) (by simpa using hx)
      rw [← form_scale h₂, hT, scale_scale h₂] at h
      exact h)
    (T.trans e) (fun v => by
      simp only [LinearEquiv.trans_apply, LinearMap.comp_apply, hT]
      rw [scale_scale h₁, heJ])
    (fun a x i => by
      have e₁ := he a (x.1, 0) i
      have e₂ := he a (0, x.2) i
      simp only [Prod.smul_mk, smul_zero] at e₁ e₂
      simp only [LinearEquiv.trans_apply, hT, scale_tmul, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
        Complex.real_smul, Prod.smul_fst, Prod.smul_snd, e₁, e₂]
      ring)
  refine ⟨g, ty, P, hP, hty, fun ε hε => ?_⟩
  have hsq : ∀ j, ty j (H.rt : E) ^ 2 = -(H.d : ℂ) := fun j => by
    have := congrArg (fun x : 𝓞 E => ty j (x : E)) H.rt_sq
    simpa using this
  have hsC : (s : ℂ) ^ 4 = H.d := by exact_mod_cast hs
  have hs0' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
  have hε2 : (((ε : ℤ) : ℂ) * H.rt0) ^ 2 = -(H.d : ℂ) := by
    have e : ((ε : ℤ) : ℂ) ^ 2 = 1 := by exact_mod_cast (Int.units_sq ε ▸ rfl : ((ε ^ 2 : ℤˣ) : ℤ) = 1)
    rw [mul_pow, e, H.sqrt_neg_disc_sq, _root_.one_mul]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, (δ : ℂ) * Complex.I * (((ε : ℤ) : ℂ) * H.rt0) = s ^ 2 := by
    have : (Complex.I * (((ε : ℤ) : ℂ) * H.rt0)) ^ 2 = ((s : ℂ) ^ 2) ^ 2 := by
      rw [mul_pow, hε2, Complex.I_sq, ← hsC]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
    · exact ⟨1, by push_cast; linear_combination h⟩
    · exact ⟨-1, by push_cast; linear_combination -h⟩
  have hm : (((1 : 𝓞 E), traceDual H ((δ * H.rt) • 1)) : (hypDatum H).La) ∈ lat hP (((ε : ℤ) : ℂ) * H.rt0) := by
    intro j hj
    have hj' : ty j (H.rt : E) = -(((ε : ℤ) : ℂ) * H.rt0) :=
      (sq_eq_sq_iff_eq_or_eq_neg.1 ((hsq j).trans hε2.symm)).resolve_left hj
    have e₁ := he (δ * H.rt) (1, 0) j
    simp only [Prod.smul_mk, smul_zero] at e₁
    rw [hPe]
    simp only [LinearEquiv.trans_apply, hT, scale_tmul, map_add, LinearEquiv.map_smul, Pi.add_apply, Pi.smul_apply,
      Complex.real_smul, ← hypJ_inl, heJ, smul_eq_mul] at e₁ ⊢
    rw [e₁]
    push_cast
    rw [map_mul, show ty j ((δ : 𝓞 E) : E) = δ by simp, hj']
    field_simp
    linear_combination -(e (1 ⊗ₜ (1, 0)) j) * hδ
  rw [hε, Submodule.mem_bot] at hm
  exact one_ne_zero (congrArg Prod.fst hm)
end GlobalTheory.PureTypeModel
