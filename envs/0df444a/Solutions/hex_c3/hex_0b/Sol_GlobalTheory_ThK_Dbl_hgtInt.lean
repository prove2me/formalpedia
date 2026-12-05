-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.hgtInt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:04:12.341079+00:00
-- url     : https://prove2.me/submissions/b88de70a-495c-417b-9261-b8f611718e61

import Definitions.hex_39.hex_8c.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtIntOf
import Definitions.hex_ce.hex_61.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CartanBound2
import Definitions.hex_19.hex_68.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtInt
import Theorems.hex_da.hex_3e.Thm_GlobalTheory_AdelicU_HeightProper_exists_compact_adeles
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_67.hex_d6.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_infiniteAdeleRing_of_numberField_field
import Theorems.hex_1b.hex_d4.Thm_GlobalTheory_CompanionTheory_AdeleModule_distribHaarChar_principal
import Theorems.hex_88.hex_ed.Thm_GlobalTheory_Doubling_IwasawaOf_continuous_hgtOf
import Theorems.hex_59.hex_ec.Thm_GlobalTheory_Doubling_IwasawaOf_hgtOf_mul
import Theorems.hex_03.hex_3d.Thm_GlobalTheory_Doubling_absE_apply
import Theorems.hex_ca.hex_41.Thm_GlobalTheory_Doubling_absE_inclR
import Theorems.hex_d3.hex_e9.Thm_GlobalTheory_Doubling_absEw_unitInf
import Theorems.hex_cd.hex_08.Thm_GlobalTheory_Doubling_algebraMap_norm_eq
import Theorems.hex_8a.hex_7d.Thm_GlobalTheory_Doubling_continuous_absE
import Theorems.hex_f7.hex_bc.Thm_GlobalTheory_Doubling_continuous_blkGL
import Theorems.hex_59.hex_a6.Thm_GlobalTheory_Doubling_continuous_norm_tens
import Theorems.hex_8f.hex_cd.Thm_GlobalTheory_Doubling_hgtOf_pos
import Theorems.hex_9c.hex_55.Thm_GlobalTheory_Doubling_hom_pos
import Theorems.hex_33.hex_4e.Thm_GlobalTheory_Doubling_isTopologicalRing_tens
import Theorems.hex_28.hex_bc.Thm_GlobalTheory_Doubling_isUnit_det_JR
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_Doubling_iwasawaOf_of_isCompact
import Theorems.hex_e2.hex_72.Thm_GlobalTheory_Doubling_mem_siegelOf
import Theorems.hex_e2.hex_0b.Thm_GlobalTheory_Doubling_norm_inclR
import Theorems.hex_49.hex_0a.Thm_GlobalTheory_Doubling_t2Space_tensorProduct_finiteExtension
import Theorems.hex_26.hex_ad.Thm_GlobalTheory_SmoothForms_denom_global
import Theorems.hex_69.hex_21.Thm_GlobalTheory_ThK_Dbl_Hgt_count_grp
import Theorems.hex_68.hex_82.Thm_GlobalTheory_ThK_Dbl_Hgt_det_ne
import Theorems.hex_bc.hex_ed.Thm_GlobalTheory_ThK_Dbl_Hgt_exists_cover
import Theorems.hex_5f.hex_99.Thm_GlobalTheory_ThK_Dbl_Hgt_exists_rho
import Theorems.hex_6d.hex_b5.Thm_GlobalTheory_ThK_Dbl_Hgt_graph_alg
import Theorems.hex_de.hex_26.Thm_GlobalTheory_ThK_Dbl_Hgt_integrable_of_count
import Theorems.hex_fd.hex_83.Thm_GlobalTheory_ThK_Dbl_Hgt_isPar_iff
import Theorems.hex_e7.hex_32.Thm_GlobalTheory_ThK_Dbl_Hgt_isStab2_stab2
import Theorems.hex_af.hex_50.Thm_GlobalTheory_ThK_Dbl_Hgt_iwasawa2
import Theorems.hex_e0.hex_49.Thm_GlobalTheory_ThK_Dbl_Hgt_nnnorm_nat
import Theorems.hex_b5.hex_17.Thm_GlobalTheory_ThK_Dbl_St_exists_section
import Theorems.hex_e5.hex_66.Thm_GlobalTheory_ThK_Dbl_St_isCompact_latHat
import Theorems.hex_7c.hex_d2.Thm_GlobalTheory_ThK_Dbl_St_isCompact_of_units
import Theorems.hex_a2.hex_d0.Thm_GlobalTheory_ThK_Dbl_St_vec_bound
import Theorems.hex_25.hex_26.Thm_PositivityTheory_ThKG_Tow_Levi_piInf_cA
import Theorems.hex_ab.hex_1d.Thm_PositivityTheory_ThKG_Tow_Levi_piInf_incl
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (L : Submodule (𝓞 E) (Fin n → E))
section Lemmas
variable {σ Q L} {a : GL (Fin n) (AF F ⊗[F] E)}
variable [Submodule.IsLattice E L]
end Lemmas
end GlobalTheory.Doubling
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Hgt
open scoped Matrix TensorProduct NNReal
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling GlobalTheory.CompanionTheory.IwaDbl GlobalTheory.WeilM
open GlobalTheory.CompanionTheory.IwaDbl.FrameCore
open Formalism.UG (cT bc)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
omit [NumberField E]
end GlobalTheory.ThK.Dbl.Hgt
end
end
section
noncomputable section
namespace GlobalTheory.Doubling
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (tensNU)
section Norm
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']
end Norm
end GlobalTheory.Doubling
end
end
section
noncomputable section
namespace GlobalTheory.Doubling
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (tensNU)
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}
end GlobalTheory.Doubling
end
end
section
noncomputable section
namespace GlobalTheory.Doubling
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (tensNU)
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}
end GlobalTheory.Doubling
end
end
section
noncomputable section
namespace GlobalTheory.Doubling
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (tensNU)
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}
end GlobalTheory.Doubling
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Hgt
open scoped NNReal ENNReal TensorProduct Pointwise
open NumberField IsDedekindDomain MeasureTheory Topology GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem compact_bound {Ω : Set (AF F)} (hΩ : IsCompact Ω) : ∃ (c : ℕ) (R : ℝ≥0), 0 < c ∧
    ∀ a ∈ Ω, (∀ w, ‖evInf F w a‖₊ ≤ R) ∧ ∀ v, ‖(c : Fv F v) * evFin F v a‖ ≤ 1 := by
  choose R hR using fun w => (hΩ.image (f := fun a => ‖evInf F w a‖₊)
    (Continuous.nnnorm ((continuous_apply w).comp continuous_fst))).bddAbove
  let O : ℕ+ → Set (AF F) := fun c => {a | ∀ v, ‖((c : ℕ) : Fv F v) * evFin F v a‖ ≤ 1}
  have hO : ∀ c, IsOpen (O c) := fun c => by
    have := (RestrictedProduct.isOpen_forall_mem (R := fun v : Pl F => Fv F v) (A := fun v => v.adicCompletionIntegers F)
      fun v => Valued.isOpen_valuationSubring _).preimage
        (show Continuous fun a : AF F => ((c : ℕ) : Af F) * a.2 from continuous_const.mul continuous_snd)
    convert this using 1
    ext a
    refine forall_congr' fun v => ?_
    rw [← map_natCast (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F v)]
    exact Valued.toNormedField.norm_le_one_iff
  have mono : ∀ c d : ℕ+, O c ⊆ O (c * d) := fun c d a ha v => by
    rw [PNat.mul_coe, Nat.cast_mul, mul_right_comm, norm_mul]
    exact mul_le_one₀ (ha v) (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  have cov : Ω ⊆ ⋃ c, O c := fun a _ => by
    obtain ⟨d, d0, -, hd⟩ := GlobalTheory.SmoothForms.denom_global (fun v => max 1 ‖evFin F v a‖₊) (fun _ => le_max_left _ _)
      ((Filter.eventually_cofinite.1 a.2.2).subset fun v hv h =>
        hv (max_eq_left (by exact_mod_cast Valued.toNormedField.norm_le_one_iff.2 h)))
    exact Set.mem_iUnion.2 ⟨⟨d, d0⟩, fun v => hd v _ (le_max_right _ _)⟩
  obtain ⟨c, hc⟩ := hΩ.elim_directed_cover O hO cov fun c d => ⟨c * d, mono c d, mul_comm d c ▸ mono d c⟩
  exact ⟨c, Finset.univ.sup R, c.2, fun a ha => ⟨fun w => (hR w ⟨a, ha, rfl⟩).trans (Finset.le_sup (Finset.mem_univ w)), hc ha⟩⟩
end GlobalTheory.ThK.Dbl.Hgt
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Hgt
open scoped NNReal ENNReal TensorProduct Pointwise
open NumberField IsDedekindDomain MeasureTheory Topology GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem scale_core {ρ : (AF F)ˣ} (r1 : ∀ w, ‖evInf F w ρ‖₊ = 2⁻¹) (r2 : ∀ v, evFin F v ρ = 1) (ν : (AF F)ˣ) {R : ℝ≥0} (hR : 1 ≤ R)
    (h1 : ∀ w, ‖evInf F w ν‖₊ ≤ R) (h2 : ∀ v, ‖evFin F v ν‖₊ ≤ 1) (hf : (Function.mulSupport fun v => ‖evFin F v ν‖₊).Finite) {i : ℕ}
    (h : R ^ Fintype.card (InfinitePlace F) ≤ 2 ^ i * ((∏ w, ‖evInf F w ν‖₊) * ∏ᶠ v, ‖evFin F v ν‖₊)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2 ^ i ∧ (∀ w, ‖evInf F w (m * ρ.1 ^ (2 * i) * (ν⁻¹).1)‖ ≤ 1) ∧
      ∀ v, ‖evFin F v (m * ρ.1 ^ (2 * i) * (ν⁻¹).1)‖ ≤ 1 := by
  classical
  set D := R ^ Fintype.card (InfinitePlace F) with hD
  have D0 : 0 < D := by positivity
  have hP : ∏ w, ‖evInf F w ν‖₊ ≤ D := Finset.prod_le_pow_card _ _ _ fun w _ => h1 w
  have hQ : ∏ᶠ v, ‖evFin F v ν‖₊ ≤ 1 := finprod_induction (· ≤ 1) le_rfl (fun _ _ => mul_le_one') h2
  have n0 : ∀ v, 0 < ‖evFin F v ν‖₊ := fun v => nnnorm_pos.2 (ν.isUnit.map _).ne_zero
  obtain ⟨m, m0, hm, hv⟩ := GlobalTheory.SmoothForms.denom_global (fun v => ‖evFin F v ν‖₊⁻¹) (fun v => (one_le_inv₀ (n0 v)).2 (h2 v))
    (by rwa [Function.mulSupport_fun_inv])
  have a1 : 1 ≤ 2 ^ i * ∏ᶠ v, ‖evFin F v ν‖₊ := le_of_mul_le_mul_left
    ((mul_one D).trans_le (h.trans ((mul_le_mul_right (mul_le_mul_left hP _) _).trans_eq (mul_left_comm _ _ _)))) D0
  have hm' : (m : ℝ≥0) ≤ 2 ^ i := by
    rw [finprod_inv_distrib] at hm
    exact hm.trans (inv_le_of_inv_le₀ (by positivity) ((inv_le_iff_one_le_mul₀' (by positivity)).2 a1))
  refine ⟨m, m0, by exact_mod_cast hm', fun w => ?_, fun v => ?_⟩
  · have a2 : ∏ w, ‖evInf F w ν‖₊ ≤ ‖evInf F w ν‖₊ * D := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
      exact mul_le_mul_right ((Finset.prod_le_pow_card _ _ _ fun w _ => h1 w).trans
        (pow_le_pow_right₀ hR (Finset.card_le_univ _))) _
    have a3 : 1 ≤ 2 ^ i * ‖evInf F w ν‖₊ := le_of_mul_le_mul_left
      ((mul_one D).trans_le (h.trans ((mul_le_mul_right (mul_le_mul' a2 hQ) _).trans_eq (by ring)))) D0
    have a4 : ‖evInf F w ν‖₊⁻¹ ≤ 2 ^ i := (inv_le_iff_one_le_mul₀ (nnnorm_pos.2 (ν.isUnit.map _).ne_zero)).2 a3
    rw [← coe_nnnorm, NNReal.coe_le_one]
    rw [map_mul, map_mul, map_pow, map_natCast, map_units_inv, nnnorm_mul, nnnorm_mul, nnnorm_pow, nnnorm_inv, nnnorm_nat, r1]
    refine (mul_le_mul' (mul_le_mul_left hm' _) a4).trans_eq ?_
    rw [inv_pow, two_mul, pow_add]; field_simp
  · rw [map_mul, map_mul, map_pow, map_natCast, map_units_inv, r2, one_pow, mul_one]
    exact hv v _ (nnnorm_inv _).le
end GlobalTheory.ThK.Dbl.Hgt
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Hgt
open scoped NNReal ENNReal TensorProduct Pointwise
open NumberField IsDedekindDomain MeasureTheory Topology GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem scale_ad (hF : IsTotallyReal F) {ρ : (AF F)ˣ} (r1 : ∀ w, ‖evInf F w ρ‖₊ = 2⁻¹) (r2 : ∀ v, evFin F v ρ = 1) {Ω : Set (AF F)}
    (hΩ : IsCompact Ω) : ∃ (i₀ : ℕ) (C : Set (AF F)), IsCompact C ∧ (∀ i m : ℕ, m ≤ 2 ^ i → m * ρ.1 ^ (2 * i) ∈ C) ∧
      ∀ u : (AE F E)ˣ, Algebra.norm (AF F) u.1 ∈ Ω → absE F E u ≤ 2 ^ i₀ ∧ ∀ j : ℕ, (1 / 2 : ℝ) ^ j ≤ absE F E u →
        ∃ m : ℕ, 0 < m ∧ m ≤ 2 ^ (j + i₀) ∧ ∃ x ∈ C, m * ρ.1 ^ (2 * (j + i₀)) = x * Algebra.norm (AF F) u.1 := by
  obtain ⟨c, R₀, c0, hc⟩ := compact_bound hΩ
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank F E = k + 1 := Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  obtain ⟨c', R, -, hR⟩ := compact_bound (hΩ.image (continuous_const_mul ((c : AF F) ^ (k + 1))))
  obtain ⟨C, hC, hC'⟩ := HeightProper.exists_compact_adeles (F := F) (fun _ => 1) 1
  have mem : ∀ a : AF F, (∀ w, ‖evInf F w a‖ ≤ 1) → (∀ v, ‖evFin F v a‖ ≤ 1) → a ∈ C := fun a h1 h2 =>
    hC' a h1 1 one_pos (by simp) (by simpa using h2)
  obtain ⟨i₀, hi⟩ := pow_unbounded_of_one_lt (max 1 R ^ Fintype.card (InfinitePlace F)) (one_lt_two (α := ℝ≥0))
  refine ⟨i₀, C ∪ (· * (c : AF F) ^ (k + 1)) '' C, hC.union (hC.image (continuous_mul_const _)), fun i m hm => .inl (mem _
    (fun w => ?_) fun v => ?_), fun u hu => ?_⟩
  · rw [← coe_nnnorm, NNReal.coe_le_one]
    rw [map_mul, map_pow, map_natCast, nnnorm_mul, nnnorm_pow, nnnorm_nat, r1, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hm.trans (Nat.pow_le_pow_right two_pos (by omega))
  · rw [map_mul, map_pow, map_natCast, r2, one_pow, mul_one]
    exact IsUltrametricDist.norm_natCast_le_one _ _
  set u' := Units.map (inclR (F := F) (AF F)).toMonoidHom (Units.mk0 (c : E) (Nat.cast_ne_zero.2 c0.ne')) * u with hu'
  have e1 : absE F E u = absE F E u' := by rw [hu', map_mul, absE_inclR, one_mul]
  set ν : (AF F)ˣ := Units.map (Algebra.norm (AF F)) u'
  have e2 : ν.1 = (c : AF F) ^ (k + 1) * Algebra.norm (AF F) u.1 := by
    change Algebra.norm (AF F) (inclR (F := F) (AF F) (c : E) * u.1) = _
    rw [map_mul, norm_inclR, ← map_natCast (algebraMap F E), Algebra.norm_algebraMap, hk, map_pow, map_natCast]
  have e3 : absE F E u' = (∏ w, ‖evInf F w ν‖₊) * ∏ᶠ v, ‖evFin F v ν‖₊ := by
    simp only [absE_apply, absEv_unitFin, absEw_unitInf, IsTotallyReal.mult_eq, pow_one]; rfl
  have h1 : ∀ w, ‖evInf F w ν‖₊ ≤ max 1 R := fun w => ((hR _ ⟨_, hu, e2.symm⟩).1 w).trans (le_max_right _ _)
  have h2 : ∀ v, ‖evFin F v ν‖₊ ≤ 1 := fun v => by
    rw [← NNReal.coe_le_one, coe_nnnorm]
    rw [e2, map_mul, map_pow, map_natCast, pow_succ, mul_assoc, norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)) (norm_nonneg _) ((hc _ hu).2 v)
  refine ⟨?_, fun j hj => ?_⟩
  · rw [e1, e3]
    exact (mul_le_of_le_one_right' (finprod_induction (· ≤ 1) le_rfl (fun _ _ => mul_le_one') h2)).trans
      ((Finset.prod_le_pow_card _ _ _ fun w _ => h1 w).trans hi.le)
  · obtain ⟨m, m0, m1, m2, m3⟩ := scale_core r1 r2 ν (le_max_left _ _) h1 h2
      (by have := finite_mulSupport_absEv u'; simp only [absEv_unitFin] at this; exact this) (i := j + i₀) (by
        rw [← e3, ← e1, pow_add, mul_right_comm]
        refine hi.le.trans (le_mul_of_one_le_left' ?_)
        rw [one_div, inv_pow, inv_le_iff_one_le_mul₀' (by positivity)] at hj
        exact_mod_cast hj)
    exact ⟨m, m0, m1, _, .inr ⟨_, mem _ m2 m3, rfl⟩, by
      beta_reduce
      rw [mul_assoc _ _ (Algebra.norm _ _), ← e2, Units.inv_mul_cancel_right]⟩
end GlobalTheory.ThK.Dbl.Hgt
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Hgt
open scoped NNReal ENNReal TensorProduct Pointwise
open NumberField IsDedekindDomain MeasureTheory Topology GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem count_ad (hF : IsTotallyReal F) {B κ : Type} [Ring B] [Algebra (AF F) B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
    [ContinuousSMul (AF F) B] [Fintype κ] (c : B ≃ₗ[AF F] (κ → AF F)) (hc : Continuous c) (hc' : Continuous c.symm)
    (H : Subgroup Bˣ) (hH : IsClosed (H : Set Bˣ)) {Ω : Set B} (hΩ : IsCompact Ω) {Ω₀ : Set (AF F)} (h₀ : IsCompact Ω₀)
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] :
    ∃ (R : ℝ≥0) (C : ℝ≥0∞) (b : ℝ≥0), 1 ≤ R ∧ C ≠ ⊤ ∧ (∀ u : (AE F E)ˣ, Algebra.norm (AF F) u.1 ∈ Ω₀ → absE F E u ≤ R) ∧ ∀ j : ℕ,
      μ {g | ∃ u : (AE F E)ˣ, Algebra.norm (AF F) u.1 ∈ Ω₀ ∧ (1 / 2 : ℝ) ^ j ≤ absE F E u ∧
        Algebra.norm (AF F) u.1 • g.1.1 ∈ Ω ∧ Algebra.norm (AF F) u.1 • (g⁻¹).1.1 ∈ Ω} ≤ C * b ^ j := by
  have := t2Space_adeleRing' (F := F)
  obtain ⟨ρ, r1, r2⟩ := exists_rho (F := F)
  obtain ⟨i₀, C, hC, c1, c2⟩ := scale_ad (E := E) hF r1 r2 h₀
  obtain ⟨V, hV, hV0⟩ := exists_compact_mem_nhds (0 : AF F)
  obtain ⟨X, U, hX, hU, hcount⟩ := count_grp c hc hc' H hH (hC.smul_set hΩ) (hV.add hV.neg)
  have : BorelSpace (AF F) := ⟨rfl⟩
  let ν : Measure (AF F) := Measure.addHaar
  have : ν.Regular := Measure.regular_of_isAddLeftInvariant hV ⟨0, mem_interior_iff_mem_nhds.2 hV0⟩ hV.measure_lt_top.ne
  have v0 : ν V ≠ 0 := (Measure.measure_pos_of_mem_nhds ν hV0).ne'
  have hZ := (hX.add ((hC.mul hC).mul hV)).measure_lt_top (μ := ν)
  set Z := X + C * C * V
  set δ := distribHaarChar (AF F) ρ⁻¹
  set A := ν Z / ν V
  have hA : A ≠ ⊤ := ENNReal.div_ne_top hZ.ne v0
  set q := Fintype.card κ
  have key : ∀ i m : ℕ, 0 < m → m ≤ 2 ^ i → μ {g | ((m : AF F) * ρ.1 ^ (2 * i)) • g.1.1 ∈ C • Ω ∧
      ((m : AF F) * ρ.1 ^ (2 * i)) • (g⁻¹).1.1 ∈ C • Ω} ≤ (A * (δ ^ 4) ^ i) ^ q * μ U := fun i m m0 hm => by
    let l : (AF F)ˣ := Units.map (algebraMap F (AF F) : F →* AF F) (Units.mk0 (m : F) (Nat.cast_ne_zero.2 m0.ne')) * ρ ^ (2 * i)
    have el : l.1 = m * ρ.1 ^ (2 * i) := by simp [l]
    have dl : distribHaarChar (AF F) (l * l) * (δ ^ 4) ^ i = 1 := by
      have p := GlobalTheory.CompanionTheory.AdeleModule.distribHaarChar_principal F (Units.mk0 (m : F) (Nat.cast_ne_zero.2 m0.ne'))
      simp only [l, δ, map_mul]
      rw [p, one_mul]
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_one (distribHaarChar (G := (AF F)ˣ) (AF F))]
      congr 1; group
    have ev := distribHaarChar_mul ν (l * l) V
    obtain ⟨s, hs, hs'⟩ := exists_cover ν (X := X) (V := (l * l) • V) (Z := Z) (hV.smul _).measurableSet
      (ev ▸ mul_ne_zero (ENNReal.coe_ne_zero.2 (distribHaarChar_pos (g := l * l)).ne') v0) hZ.ne (by
        rintro x hx _ ⟨v, hv, rfl⟩
        exact Set.add_mem_add hx (Set.mul_mem_mul (Set.mul_mem_mul (el ▸ c1 i m hm) (el ▸ c1 i m hm)) hv))
    rw [← el]
    refine (hcount l s (fun x hx => ?_) μ).trans (mul_le_mul_left (pow_le_pow_left' ?_ _) _)
    · obtain ⟨y, hy, _, ⟨v, hv, rfl⟩, _, ⟨v', hv', rfl⟩, e⟩ := hs' x hx
      exact ⟨y, hy, v + -v', Set.add_mem_add hv (Set.neg_mem_neg.2 hv'), e.trans (by rw [← sub_eq_add_neg, mul_sub]; rfl)⟩
    · have : (s.card : ℝ≥0∞) * distribHaarChar (AF F) (l * l) ≤ A := by
        rw [ENNReal.le_div_iff_mul_le (.inl v0) (.inl hV.measure_lt_top.ne), mul_assoc, ev]; exact hs
      refine le_of_eq_of_le ?_ (mul_le_mul_left this _)
      rw [mul_assoc]
      norm_cast
      rw [dl, mul_one]
  refine ⟨2 ^ i₀, A ^ q * μ U * (2 * (δ ^ 4) ^ q : ℝ≥0) ^ i₀, 2 * (δ ^ 4) ^ q, one_le_pow₀ one_le_two,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hA) hU.measure_lt_top.ne) (ENNReal.pow_ne_top ENNReal.coe_ne_top),
    fun u hu => (c2 u hu).1, fun j => ?_⟩
  refine (measure_mono (t := ⋃ m ∈ Finset.Icc 1 (2 ^ (j + i₀)), _) ?_).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun m hm => key (j + i₀) m (Finset.mem_Icc.1 hm).1 (Finset.mem_Icc.1 hm).2).trans_eq ?_))
  · rintro g ⟨u, h1, h2, h3, h4⟩
    obtain ⟨m, m0, m1, x, hx, e⟩ := (c2 u h1).2 j h2
    refine Set.mem_iUnion₂.2 ⟨m, Finset.mem_Icc.2 ⟨m0, m1⟩, ?_⟩
    rw [Set.mem_ofPred_eq, e, mul_smul, mul_smul]
    exact ⟨Set.smul_mem_smul hx h3, Set.smul_mem_smul hx h4⟩
  · simp only [Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
    push_cast
    ring
end GlobalTheory.ThK.Dbl.Hgt
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Hgt
open scoped Matrix TensorProduct NNReal
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling GlobalTheory.CompanionTheory.IwaDbl GlobalTheory.WeilM
open GlobalTheory.CompanionTheory.IwaDbl.FrameCore
open Formalism.UG (cT bc)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
theorem hgtEx_core {B : Base F E} (hB : B.IsGood σ) {r s : ℕ} (hY : Y.IsHerm σ B r s ∨ Y.IsSkew σ B r s)
    (hK : IsCompact (stab2 σ Y B : Set (G2 σ Y))) :
    (∃ K a, IsStab2 (σ := σ) (Y := Y) B K ∧ IsHgt K a ∧ Continuous a ∧ ∀ x, 0 < a x) ∧
    ∃ e : UA σ Y.J × UA σ Y.J →* G2 σ Y, Continuous e ∧ ∀ h h', IsEmb h h' (e (h, h')) := by
  have := isTopologicalRing_tens (F := F) (E := E) (R := AF F)
  have := t2Space_adeleRing' (F := F)
  have := t2Space_tensorProduct_finiteExtension (F := F) (E := E) (R := AF F)
  have hI := iwasawaOf_of_isCompact (ν := absE F E) continuous_subtype_val continuous_absE hK (iwasawa2 hB hY)
  refine ⟨⟨_, fun x => hgtOf (Equiv.refl _) (UG (cA σ) (dbl (incM F Y.J))).subtype (absE F E) (stab2 σ Y B) x, isStab2_stab2 B,
    ⟨fun x => ?_, fun p t hp k hk => ?_⟩,
    NNReal.continuous_coe.comp (hI.continuous_hgtOf continuous_subtype_val continuous_absE hK), fun x => hgtOf_pos x⟩,
    emb2 σ Y, ((continuous_blkGL _).comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _, fun _ _ => rfl⟩
  · obtain ⟨p, h⟩ := iwasawa2 hB hY x
    exact ⟨p, leviOf _ _ p, isPar_iff.2 ⟨mem_siegelOf.1 p.2, rfl⟩, h⟩
  · obtain ⟨h1, h2⟩ := isPar_iff.1 hp
    have := hI.hgtOf_mul ⟨p, mem_siegelOf.2 h1⟩ hk
    rw [show t = leviOf (Equiv.refl _) (UG (cA σ) (dbl (incM F Y.J))).subtype ⟨p, mem_siegelOf.2 h1⟩ from Units.ext h2.symm]
    exact congrArg NNReal.toReal this
end GlobalTheory.ThK.Dbl.Hgt
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped Matrix TensorProduct NNReal
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling GlobalTheory.WeilM Hgt
theorem hgtEx_of (hK : Stab2Cpt) : HgtEx := fun F E _ _ _ _ _ σ B n Y r s hB hY =>
  hgtEx_core hB hY (hK F E σ B n Y r s hB hY _ (isStab2_stab2 B))
end GlobalTheory.ThK.Dbl
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped Matrix TensorProduct NNReal
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling GlobalTheory.WeilM Hgt
theorem hgtInt_of (hC : Stab2Cpt) : HgtInt := by
  intro F E _ _ _ _ _ σ B n Y r s hB hY K a e hK ha he μ hμ
  have := isTopologicalRing_tens (F := F) (E := E) (R := AF F)
  have := t2Space_adeleRing' (F := F)
  have := t2Space_tensorProduct_finiteExtension (F := F) (E := E) (R := AF F)
  have : ContinuousSMul (AF F) (AE F E) := IsModuleTopology.toContinuousSMul (AF F) _
  have : BorelSpace (UA σ Y.J) := ⟨rfl⟩
  have cK := hC F E σ B n Y r s hB hY K hK
  obtain ⟨⟨K', a', hK', ha', ca, a0⟩, e', ce, he'⟩ := hgtEx_of hC F E σ B n Y r s hB hY
  obtain rfl : K = K' := Subgroup.ext fun k => (hK k).trans (hK' k).symm
  obtain rfl : a = a' := funext fun x => by
    obtain ⟨p, t, hp, k, hk, rfl⟩ := ha.iwa x
    rw [ha.val p t hp k hk, ha'.val p t hp k hk]
  obtain rfl : e = e' := MonoidHom.ext fun x => Subtype.ext (Units.ext ((he x.1 x.2).trans (he' x.1 x.2).symm))
  have cc : Continuous (cA (F := F) σ) := IsModuleTopology.continuous_of_linearMap (cA (F := F) σ).toLinearMap
  let T : G2 σ Y → Matrix (Fin n) (Fin n) (AE F E) := fun k => (mat2 k⁻¹ * diagCols (E := AE F E) (Fin n)).toRows₁
  let T' : G2 σ Y → Matrix (Fin n) (Fin n) (AE F E) := fun k => (mat2 k⁻¹ * diagCols (E := AE F E) (Fin n)).toRows₂
  have cm : Continuous fun k : G2 σ Y => (mat2 k⁻¹ * diagCols (E := AE F E) (Fin n)) :=
    ((Units.continuous_val.comp continuous_subtype_val).comp continuous_inv).matrix_mul continuous_const
  have cT : Continuous T := cm.matrix_submatrix _ _
  have cT' : Continuous T' := cm.matrix_submatrix _ _
  have : IsModuleTopology (AF F) (Matrix (Fin n) (Fin n) (AE F E)) :=
    inferInstanceAs (IsModuleTopology (AF F) (Fin n → Fin n → AE F E))
  let c := (Module.Free.chooseBasis (AF F) (Matrix (Fin n) (Fin n) (AE F E))).equivFun
  obtain ⟨R, C, b, h1, h2, h3, h4⟩ := count_ad (E := E) hB.cm.1 c (IsModuleTopology.continuous_of_linearMap c.toLinearMap)
    (IsModuleTopology.continuous_of_linearMap c.symm.toLinearMap) (UG (cA σ) (incM F Y.J))
    (isClosed_eq (((Units.continuous_val.matrix_transpose).matrix_mul continuous_const).matrix_mul
      (Units.continuous_val.matrix_map cc)) continuous_const)
    ((cK.image ((cc.comp cT'.matrix_det).smul (cT.matrix_mul cT'.matrix_adjugate))).union
      (cK.image ((cc.comp cT.matrix_det).smul (cT'.matrix_mul cT.matrix_adjugate))))
    (cK.image (continuous_norm_tens.comp cT.matrix_det)) μ
  have key : ∀ g : UA σ Y.J, ∃ k ∈ K, ∃ t : GL (Fin n) (AE F E), a (e (1, g)) = absE F E (Matrix.GeneralLinearGroup.det t) ∧
      T k = t.1 ∧ T' k = mat g⁻¹ * t.1 := fun g => by
    obtain ⟨p, t, hp, k, hk, h⟩ := ha.iwa (e (1, g))
    have e1 : k⁻¹ = e (1⁻¹, g⁻¹) * p := by rw [← Prod.inv_mk, map_inv, h]; group
    have hp' : (mat2 p * diagCols (E := AE F E) (Fin n)) = (diagCols (E := AE F E) (Fin n) * t.1) := hp
    have e2 : (mat2 k⁻¹ * diagCols (E := AE F E) (Fin n)) = Matrix.fromRows t.1 (mat g⁻¹ * t.1) := by
      rw [e1, show mat2 (e (1⁻¹, g⁻¹) * p) = mat2 (e (1⁻¹, g⁻¹)) * mat2 p from rfl, Matrix.mul_assoc, hp', he, inv_one,
        show mat (1 : UA σ Y.J) = 1 from rfl, diagCols, Matrix.fromRows_mul, Matrix.fromBlocks_mul_fromRows]
      simp
    exact ⟨k, hk, t, by rw [h, ha.val p t hp k hk], congrArg Matrix.toRows₁ e2, congrArg Matrix.toRows₂ e2⟩
  refine integrable_of_count μ (ca.comp (ce.comp (Continuous.prodMk_right 1))).measurable (fun g => a0 _) (R := R) h1 (fun g => ?_)
    h2 b fun j => (measure_mono fun g hg => ?_).trans (h4 j)
  · obtain ⟨k, hk, t, e1, e2, -⟩ := key g
    exact e1.trans_le (h3 _ ⟨k, hk, congrArg (fun x => Algebra.norm (AF F) (Matrix.det x)) e2⟩)
  · obtain ⟨k, hk, t, e1, e2, e3⟩ := key g
    have hd : (mat g⁻¹).det * (cA σ).toRingHom (mat g⁻¹).det = 1 := by
      have h := congrArg Matrix.det (show (mat g⁻¹)ᵀ * incM F Y.J * (mat g⁻¹).map (cA σ) = incM F Y.J from (g⁻¹).2)
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        show ((mat g⁻¹).map (cA σ)).det = (cA σ).toRingHom (mat g⁻¹).det from ((cA σ).toRingHom.map_det _).symm] at h
      refine (isUnit_det_JR (R := AF F) (det_ne hY)).mul_left_cancel ?_
      change (incM F Y.J).det * _ = (incM F Y.J).det * _
      linear_combination h
    obtain ⟨q1, q2⟩ := Hgt.graph_alg (cA σ).toRingHom (g := mat g) g.1.mul_inv e3 hd
    have q : ∀ X : Matrix (Fin n) (Fin n) (AE F E), Algebra.norm (AF F) t.1.det • X = (t.1.det * (cA σ).toRingHom t.1.det) • X :=
      fun X => by rw [← algebraMap_smul (AE F E), algebraMap_norm_eq hB.cm, ← cA_eq]; rfl
    refine ⟨Matrix.GeneralLinearGroup.det t, ⟨k, hk, congrArg (fun x => Algebra.norm (AF F) (Matrix.det x)) e2⟩, e1 ▸ hg,
      .inl ⟨k, hk, Eq.symm ((q _).trans (q1.trans ?_))⟩, .inr ⟨k, hk, Eq.symm ((q _).trans (q2.trans ?_))⟩⟩ <;> rw [← e2] <;> rfl
end GlobalTheory.ThK.Dbl
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section GeneralLinearIntegers
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
end GeneralLinearIntegers
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.St
open PositivityTheory.ThKG.Tow
open scoped TensorProduct Matrix Pointwise RestrictedProduct
open NumberField IsDedekindDomain Topology Filter GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
attribute [local instance] ae_ring ae_t2 ae_smul
theorem fin_bound (X : Spc F E n) (hX : X.L.IsLattice E) (i j : Fin n) :
    ∃ C : Set (AE F E), IsCompact C ∧ ∀ M : Matrix (Fin n) (Fin n) (AE F E),
      (∀ y ∈ latHat X, M *ᵥ y ∈ latHat X) → eF F • M i j ∈ C := by
  obtain ⟨C, hC, h⟩ := vec_bound X hX (Pi.single j 1)
  refine ⟨(fun z => z i) '' C, hC.image (continuous_apply i), fun M hM => ⟨_, h M hM, ?_⟩⟩
  have : incV F (Pi.single j 1 : Fin n → E) = Pi.single j 1 := funext fun k => by
    by_cases hk : k = j
    · subst hk; simp [incV]
    · simp [incV, hk]
  rw [this, Matrix.mulVec_smul, Matrix.mulVec_single_one]
  rfl
end GlobalTheory.ThK.Dbl.St
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.St
open PositivityTheory.ThKG.Tow
open scoped TensorProduct Matrix Pointwise RestrictedProduct
open NumberField IsDedekindDomain Topology Filter GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
theorem cartan_bound {n : ℕ} {M θ : Matrix (Fin n) (Fin n) ℂ} (h : IsCartan M θ) :
    ∃ R : ℝ, ∀ A : Matrix (Fin n) (Fin n) ℂ, Aᵀ * M * A.map star = M → Commute A θ → ∀ i j, ‖A i j‖ ≤ R := by
  let Q : (Fin n → ℂ) → ℝ := fun x => ((θ *ᵥ x) ⬝ᵥ M *ᵥ star x).re
  have hQ : Continuous Q := Complex.continuous_re.comp
    ((continuous_const.matrix_mulVec continuous_id).dotProduct (continuous_const.matrix_mulVec continuous_star))
  have hom : ∀ (t : ℝ) x, Q (t • x) = t ^ 2 * Q x := fun t x => by
    simp only [Q, star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, Complex.smul_re,
      smul_eq_mul]
    ring
  obtain ⟨c, hc, hle⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_forall_le' hQ.continuousOn (a := 0)
    fun x hx => h.2.2 x (by rintro rfl; simp at hx)
  have low : ∀ x, c * ‖x‖ ^ 2 ≤ Q x := fun x => by
    by_cases hx : x = 0
    · subst hx; simp [Q]
    · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
      have h1 := hle (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
      have h2 : Q x = ‖x‖ ^ 2 * Q (‖x‖⁻¹ • x) := by rw [← hom, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      rw [h2, mul_comm]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  refine ⟨∑ j, √(Q (Pi.single j 1) / c), fun A hA hc' i j => ?_⟩
  have inv : ∀ x, Q (A *ᵥ x) = Q x := fun x => by
    have e1 : star (A *ᵥ x) = A.map star *ᵥ star x := by
      ext k; simp [Matrix.mulVec, dotProduct]
    have e2 : θ *ᵥ A *ᵥ x = A *ᵥ θ *ᵥ x := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc'.eq]
    have e3 : (A *ᵥ θ *ᵥ x) ⬝ᵥ M *ᵥ A.map star *ᵥ star x = (θ *ᵥ x) ⬝ᵥ (Aᵀ * M * A.map star) *ᵥ star x := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (θ *ᵥ x) Aᵀ,
        Matrix.vecMul_transpose]
    simp only [Q]
    rw [e1, e2, e3, hA]
  have h1 : ‖A i j‖ ≤ ‖A *ᵥ Pi.single j 1‖ := by
    have := norm_le_pi_norm (A *ᵥ Pi.single j 1) i
    rwa [Matrix.mulVec_single_one] at this ⊢
  have h2 : ‖A *ᵥ Pi.single j 1‖ ≤ √(Q (Pi.single j 1) / c) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hc, mul_comm, ← inv]
    exact low _
  exact h1.trans (h2.trans (Finset.single_le_sum (f := fun j => √(Q (Pi.single j 1) / c))
    (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ j)))
end GlobalTheory.ThK.Dbl.St
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Tow St
open scoped Pointwise
theorem cartan_bound2 {n : ℕ} {M θ : Matrix (Fin n) (Fin n) ℂ} (h : IsCartan M θ) :
    ∃ R : ℝ, ∀ A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ, Aᵀ * dbl M * A.map star = dbl M →
      Commute A (Matrix.fromBlocks θ 0 0 (-θ)) → ∀ i j, ‖A i j‖ ≤ R := by
  let e := (finSumFinEquiv (m := n) (n := n)).symm
  have c : IsCartan ((dbl M).submatrix e e) ((Matrix.fromBlocks θ 0 0 (-θ)).submatrix e e) := by
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · simp [Matrix.fromBlocks_multiply, h.1]
    · rw [Matrix.transpose_submatrix, ← Matrix.submatrix_map, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      have : θᵀ * M * θ.map (starRingEnd ℂ) = M := h.2.1
      simp [dbl, Matrix.fromBlocks_transpose, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply, Matrix.map_neg, this]
    · obtain ⟨y, z, rfl⟩ : ∃ y z, x = Sum.elim y z ∘ e := ⟨x ∘ e.symm ∘ .inl, x ∘ e.symm ∘ .inr, by
        ext i; obtain ⟨j, rfl⟩ := e.symm.surjective i; cases j <;> simp⟩
      have q : ∀ v, 0 ≤ ((θ *ᵥ v) ⬝ᵥ M *ᵥ star v).re := fun v => by
        by_cases hv : v = 0
        · simp [hv]
        · exact (h.2.2 v hv).le
      have : ((Matrix.fromBlocks θ 0 0 (-θ)).submatrix e e *ᵥ Sum.elim y z ∘ e) ⬝ᵥ (dbl M).submatrix e e *ᵥ star (Sum.elim y z ∘ e) =
          (θ *ᵥ y) ⬝ᵥ M *ᵥ star y + (θ *ᵥ z) ⬝ᵥ M *ᵥ star z := by
        rw [show star (Sum.elim y z ∘ e) = Sum.elim (star y) (star z) ∘ e by
          ext i; obtain ⟨j, rfl⟩ := e.symm.surjective i; cases j <;> simp]
        simp [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, comp_equiv_dotProduct_comp_equiv, dbl, Matrix.fromBlocks_mulVec,
          Matrix.neg_mulVec]
      rw [this, Complex.add_re]
      by_cases hy : y = 0
      · exact add_pos_of_nonneg_of_pos (q y) (h.2.2 z fun hz => hx (by simp [hy, hz]))
      · exact add_pos_of_pos_of_nonneg (h.2.2 y hy) (q z)
  obtain ⟨R, hR⟩ := cartan_bound c
  refine ⟨R, fun A h1 h2 i j => ?_⟩
  simpa using hR (A.submatrix e e) (by
    rw [Matrix.transpose_submatrix, ← Matrix.submatrix_map, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h1])
    (by rw [Commute, SemiconjBy, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h2.eq]) (e.symm i) (e.symm j)
end GlobalTheory.ThK.Dbl
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Tow St
open scoped Pointwise
attribute [local instance] ae_ring ae_t2 ae_smul
theorem stab2Cpt : Stab2Cpt := by
  intro F E _ _ _ _ _ σ B n Y r s hB hY K hK
  obtain ⟨hL, c, c0, hc⟩ : Y.L.IsLattice E ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ w, IsCartan (c • Y.J.map (B.emb w).1) (Y.θ w) :=
    hY.elim (fun h => ⟨h.lat, 1, one_ne_zero, fun w => by simpa using h.cartan w⟩) fun h => ⟨h.lat, _, Complex.I_ne_zero, h.cartan⟩
  obtain ⟨Φ, hΦ, eΦ⟩ := exists_section hB.cm B.emb
  choose C hC h using fin_bound (F := F) Y hL
  choose R hR using fun w => cartan_bound2 (hc w)
  have hD : IsCompact (Φ '' Set.univ.pi fun w => Metric.closedBall (0 : ℂ) (R w)) :=
    (isCompact_univ_pi fun w => isCompact_closedBall _ _).image hΦ
  have hm : Continuous fun g : G2 σ Y => mat2 g := Units.continuous_val.comp continuous_subtype_val
  have hp : ∀ w, Continuous (piInf (B.emb w)) := fun w => GlobalTheory.Grow.continuous_infEmb_compInf F w (B.emb w)
  have cc : Continuous (cA (F := F) σ) := IsModuleTopology.continuous_of_linearMap (cA (F := F) σ).toLinearMap
  have cl := (isCompact_latHat Y hL.fg).isClosed
  have key : ∀ k ∈ K, mat2 k ∈ Set.univ.pi fun i => Set.univ.pi fun j =>
      (Φ '' Set.univ.pi fun w => Metric.closedBall (0 : ℂ) (R w)) + C (Sum.elim id id i) (Sum.elim id id j) := fun k hk i _ j _ => by
    obtain ⟨k1, k2⟩ := (hK k).1 hk
    rw [eΦ (mat2 k i j)]
    refine Set.add_mem_add ⟨_, fun w _ => ?_, rfl⟩ ?_
    · rw [mem_closedBall_zero_iff]
      refine hR w ((mat2 k).map (piInf (B.emb w))) ?_ (k1 w) i j
      have e := congrArg (fun X => c • Matrix.map X (piInf (B.emb w)))
        (show (mat2 k)ᵀ * dbl (incM F Y.J) * (mat2 k).map (cA σ) = dbl (incM F Y.J) from k.2)
      have d : c • (dbl (incM F Y.J)).map (piInf (B.emb w)) = dbl (c • Y.J.map (B.emb w).1) := by
        ext (a | a) (b | b) <;> simp [dbl, incM, Levi.piInf_incl]
      have d2 : ((mat2 k).map (cA σ)).map (piInf (B.emb w)) = ((mat2 k).map (piInf (B.emb w))).map star :=
        Matrix.ext fun a b => Levi.piInf_cA hB.cm _ _
      simp only [Matrix.map_mul] at e
      rwa [← Matrix.smul_mul, ← Matrix.mul_smul, d, d2] at e
    · have a := fun y hy => k2 y 0 hy (zero_mem _) k (.inl rfl)
      have b := fun y hy => k2 0 y (zero_mem _) hy k (.inl rfl)
      rw [← Matrix.fromBlocks_toBlocks (mat2 k)] at a b
      simp only [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, add_zero, zero_add] at a b
      rcases i with i | i <;> rcases j with j | j
      exacts [h i j _ fun y hy => (a y hy).1, h i j _ fun y hy => (b y hy).1, h i j _ fun y hy => (a y hy).2,
        h i j _ fun y hy => (b y hy).2]
  refine isCompact_of_units _ (isClosed_eq (((Units.continuous_val.matrix_transpose).matrix_mul continuous_const).matrix_mul
      (Units.continuous_val.matrix_map cc)) continuous_const) _ ?_ _
    (isCompact_univ_pi fun i => isCompact_univ_pi fun j => hD.add (hC _ _)) fun k hk => ⟨key k hk, key _ (inv_mem hk)⟩
  rw [show (K : Set (G2 σ Y)) = {k | _} from Set.ext hK]
  simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq]
  simp only [Set.setOf_and, Set.setOf_forall]
  have v : ∀ {f : G2 σ Y → G2 σ Y}, Continuous f → ∀ z, IsClosed ({k | (mat2 (f k) *ᵥ z) ∘ Sum.inl ∈ latHat Y} ∩
      {k | (mat2 (f k) *ᵥ z) ∘ Sum.inr ∈ latHat Y}) := fun hf z =>
    have t := (hm.comp hf).matrix_mulVec (continuous_const (y := z))
    (cl.preimage (continuous_pi fun i => (continuous_apply _).comp t)).inter
      (cl.preimage (continuous_pi fun i => (continuous_apply _).comp t))
  exact (isClosed_iInter fun w => isClosed_eq ((hm.matrix_map (hp w)).matrix_mul continuous_const)
      (continuous_const.matrix_mul (hm.matrix_map (hp w)))).inter
    (isClosed_iInter fun z => isClosed_iInter fun z' => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      (v continuous_id _).inter (v continuous_inv _))
end GlobalTheory.ThK.Dbl
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
theorem solution : HgtInt := by
  exact hgtInt_of stab2Cpt
