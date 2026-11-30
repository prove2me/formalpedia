-- Prove2me | solution 1 for BauerleRiederMDP.RegimeSwitching.theorem_4_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:13:01.425077+00:00
-- url     : https://prove2.me/submissions/49eb1fb4-30f8-4d71-bea4-fb487d6d9f37

import Mathlib
import Definitions.hex_f3.hex_c2.Def_BauerleRiederMDP_RegimeSwitching_NoArbitrageLaw
import Definitions.hex_40.hex_1e.Def_BauerleRiederMDP_RegimeSwitching_IcvLE
import Definitions.hex_2d.hex_5b.Def_BauerleRiederMDP_RegimeSwitching_IsStochMonotone
import Definitions.hex_8c.hex_31.Def_BauerleRiederMDP_RegimeSwitching_J
import Definitions.hex_50.hex_d4.Def_BauerleRiederMDP_RegimeSwitching_dReg
import Definitions.hex_c3.hex_88.Def_BauerleRiederMDP_RegimeSwitching_ciModel
import Definitions.hex_91.hex_f1.Def_BauerleRiederMDP_RegimeSwitching_dCI
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace BauerleRiederMDP.RegimeSwitching.P
theorem X_rpow_le (t γ : ℝ) (ht : 0 ≤ t) (hγ0 : 0 < γ) (hγ1 : γ < 1) : t ^ γ ≤ 1 + t := by
  rcases le_total t 1 with h | h
  · have := Real.rpow_le_one ht h hγ0.le
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h hγ1.le
    rw [Real.rpow_one] at this
    linarith
theorem X_norm_le {d : ℕ} (α z : Fin d → ℝ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ‖(1 + ∑ k, α k * z k) ^ γ‖ ≤ 2 + ‖α‖ * ∑ k, |z k| := by
  rw [Real.norm_eq_abs]
  refine (Real.abs_rpow_le_abs_rpow _ _).trans ?_
  refine (X_rpow_le _ γ (abs_nonneg _) hγ0 hγ1).trans ?_
  have h1 : |1 + ∑ k, α k * z k| ≤ 1 + ∑ k, |α k| * |z k| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl (fun k _ => abs_mul _ _)
  have h2 : ∑ k, |α k| * |z k| ≤ ‖α‖ * ∑ k, |z k| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm α k) (abs_nonneg _))
  linarith
theorem X_integrable {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hint : Integrable (fun z : Fin d → ℝ => ∑ k, |z k|) μ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (α : Fin d → ℝ) : Integrable (fun z : Fin d → ℝ => (1 + ∑ k, α k * z k) ^ γ) μ := by
  refine Integrable.mono' ((integrable_const 2).add (hint.const_mul ‖α‖)) ?_
    (Filter.Eventually.of_forall (fun z => X_norm_le α z γ hγ0 hγ1))
  exact ((Real.continuous_rpow_const hγ0.le).comp (by fun_prop)).aestronglyMeasurable
theorem X_mem_admFrac_iff {d : ℕ} (μ : Measure (Fin d → ℝ)) (α : Fin d → ℝ) :
    α ∈ admFrac μ ↔ ∀ z ∈ μ.support, 0 ≤ 1 + ∑ k, α k * z k := by
  constructor
  · intro h z hz
    have hC : IsClosed {z : Fin d → ℝ | 0 ≤ 1 + ∑ k, α k * z k} :=
      isClosed_le continuous_const (by fun_prop)
    exact Measure.support_subset_of_isClosed hC h hz
  · intro h
    show ∀ᵐ z ∂μ, 0 ≤ 1 + ∑ k, α k * z k
    filter_upwards [Measure.support_mem_ae (μ := μ)] with z hz using h z hz
theorem X_isClosed_admFrac {d : ℕ} (μ : Measure (Fin d → ℝ)) : IsClosed (admFrac μ) := by
  have : admFrac μ = ⋂ z ∈ μ.support, {α : Fin d → ℝ | 0 ≤ 1 + ∑ k, α k * z k} := by
    ext α
    simp only [X_mem_admFrac_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [this]
  exact isClosed_biInter (fun z _ => isClosed_le continuous_const (by fun_prop))
theorem X_exists_opt {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hNA : NoArbitrageLaw μ)
    (hint : Integrable (fun z : Fin d → ℝ => ∑ k, |z k|) μ)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ α ∈ admFrac μ, ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, α k * z k) ^ γ) ∂μ = powerValue μ γ := by
  let L : Submodule ℝ (Fin d → ℝ) :=
    { carrier := {φ | ∀ᵐ z ∂μ, ∑ k, φ k * z k = 0}
      add_mem' := by
        intro a b ha hb
        change ∀ᵐ z ∂μ, ∑ k, (a + b) k * z k = 0
        filter_upwards [ha, hb] with z h1 h2
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
      zero_mem' := by
        change ∀ᵐ z ∂μ, ∑ k, (0 : Fin d → ℝ) k * z k = 0
        exact Filter.Eventually.of_forall (fun z => by simp)
      smul_mem' := by
        intro c a ha
        change ∀ᵐ z ∂μ, ∑ k, (c • a) k * z k = 0
        filter_upwards [ha] with z hz
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hz, mul_zero] }
  have hL : ∀ φ, φ ∈ L ↔ ∀ᵐ z ∂μ, ∑ k, φ k * z k = 0 := fun φ => Iff.rfl
  obtain ⟨L', hLL'⟩ := Submodule.exists_isCompl L
  have hL'c : IsClosed (L' : Set (Fin d → ℝ)) := L'.closed_of_finiteDimensional
  set K : Set (Fin d → ℝ) := admFrac μ ∩ (L' : Set (Fin d → ℝ)) with hKdef
  have hKb : Bornology.IsBounded K := by
    by_contra hb
    have hex : ∀ n : ℕ, ∃ α ∈ K, (n : ℝ) + 1 < ‖α‖ := by
      intro n
      by_contra h
      push Not at h
      apply hb
      exact (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := n + 1)).subset
        (fun α hα => by simpa using h α hα)
    choose α hαK hαn using hex
    have hαpos : ∀ n, 0 < ‖α n‖ := fun n => by
      have := hαn n; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    set u : ℕ → Fin d → ℝ := fun n => ‖α n‖⁻¹ • α n with hu
    have hS : IsCompact (Metric.sphere (0 : Fin d → ℝ) 1 ∩ (L' : Set (Fin d → ℝ))) :=
      (isCompact_sphere 0 1).inter_right hL'c
    have huS : ∀ n, u n ∈ Metric.sphere (0 : Fin d → ℝ) 1 ∩ (L' : Set (Fin d → ℝ)) := by
      intro n
      refine ⟨?_, L'.smul_mem _ (hαK n).2⟩
      rw [mem_sphere_zero_iff_norm, hu, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 (hαpos n)), inv_mul_cancel₀ (hαpos n).ne']
    obtain ⟨v, hvS, φ, hφ, hlim⟩ := hS.tendsto_subseq huS
    have hae : ∀ᵐ z ∂μ, ∀ n, 0 ≤ 1 + ∑ k, α n k * z k := ae_all_iff.2 (fun n => (hαK n).1)
    have hvpos : ∀ᵐ z ∂μ, 0 ≤ ∑ k, v k * z k := by
      filter_upwards [hae] with z hz
      have hn : ∀ n, 0 ≤ ‖α (φ n)‖⁻¹ + ∑ k, u (φ n) k * z k := by
        intro n
        have e : ‖α (φ n)‖⁻¹ + ∑ k, u (φ n) k * z k =
            ‖α (φ n)‖⁻¹ * (1 + ∑ k, α (φ n) k * z k) := by
          simp only [hu, Pi.smul_apply, smul_eq_mul, mul_add, mul_one, Finset.mul_sum, mul_assoc]
        rw [e]
        exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hz _)
      have h1 : Filter.Tendsto (fun n => ‖α (φ n)‖⁻¹) Filter.atTop (nhds 0) := by
        refine tendsto_inv_atTop_zero.comp ?_
        refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
        have h3 := hφ.id_le n
        have h4 := hαn (φ n)
        have : (n : ℝ) ≤ φ n := by exact_mod_cast h3
        linarith
      have h2 : Filter.Tendsto (fun n => ∑ k, u (φ n) k * z k) Filter.atTop
          (nhds (∑ k, v k * z k)) := by
        have hc : Continuous (fun w : Fin d → ℝ => ∑ k, w k * z k) := by fun_prop
        exact (hc.tendsto v).comp hlim
      have := ge_of_tendsto' (h1.add h2) hn
      simpa using this
    have hvL : v ∈ L := hNA v hvpos
    have hv0 : v = 0 := by
      have : v ∈ L ⊓ L' := ⟨hvL, hvS.2⟩
      rw [hLL'.inf_eq_bot] at this
      exact (Submodule.mem_bot ℝ).1 this
    have := hvS.1
    rw [mem_sphere_zero_iff_norm, hv0, norm_zero] at this
    exact zero_ne_one this
  have hKc : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded ((X_isClosed_admFrac μ).inter hL'c) hKb
  have h0K : (0 : Fin d → ℝ) ∈ K := by
    refine ⟨?_, L'.zero_mem⟩
    show ∀ᵐ z ∂μ, 0 ≤ 1 + ∑ k, (0 : Fin d → ℝ) k * z k
    exact Filter.Eventually.of_forall (fun z => by simp)
  obtain ⟨R, hR⟩ := hKb.exists_norm_le
  have hcont : ContinuousOn (fun α : Fin d → ℝ => ∫ z, (1 + ∑ k, α k * z k) ^ γ ∂μ) K := by
    refine continuousOn_of_dominated (bound := fun z => 2 + R * ∑ k, |z k|)
      (fun α _ => (X_integrable μ hint γ hγ0 hγ1 α).aestronglyMeasurable) ?_
      ((integrable_const 2).add (hint.const_mul R)) ?_
    · intro α hα
      refine Filter.Eventually.of_forall (fun z => (X_norm_le α z γ hγ0 hγ1).trans ?_)
      have := hR α hα
      have hs : 0 ≤ ∑ k, |z k| := Finset.sum_nonneg (fun k _ => abs_nonneg _)
      nlinarith
    · refine Filter.Eventually.of_forall (fun z => ?_)
      exact ((Real.continuous_rpow_const hγ0.le).comp (by fun_prop)).continuousOn
  obtain ⟨αs, hαsK, hmax⟩ := hKc.exists_isMaxOn ⟨0, h0K⟩ hcont
  have hofReal : ∀ α ∈ admFrac μ, ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, α k * z k) ^ γ) ∂μ =
      ENNReal.ofReal (∫ z, (1 + ∑ k, α k * z k) ^ γ ∂μ) := by
    intro α hα
    refine (ofReal_integral_eq_lintegral_ofReal (X_integrable μ hint γ hγ0 hγ1 α) ?_).symm
    have hα' : ∀ᵐ z ∂μ, 0 ≤ 1 + ∑ k, α k * z k := hα
    filter_upwards [hα'] with z hz
    exact Real.rpow_nonneg hz _
  refine ⟨αs, hαsK.1, le_antisymm ?_ ?_⟩
  · unfold powerValue
    exact le_iSup₂ (f := fun α (_ : α ∈ admFrac μ) =>
      ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, α k * z k) ^ γ) ∂μ) αs hαsK.1
  · unfold powerValue
    refine iSup₂_le (fun α hα => ?_)
    have hmem : α ∈ L ⊔ L' := by rw [hLL'.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, p, hp, hyp⟩ := Submodule.mem_sup.1 hmem
    have hy' : ∀ᵐ z ∂μ, ∑ k, y k * z k = 0 := (hL y).1 hy
    have heq : ∀ᵐ z ∂μ, ∑ k, α k * z k = ∑ k, p k * z k := by
      filter_upwards [hy'] with z hz
      rw [← hyp]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hz, zero_add]
    have hα' : ∀ᵐ z ∂μ, 0 ≤ 1 + ∑ k, α k * z k := hα
    have hpA : p ∈ admFrac μ := by
      show ∀ᵐ z ∂μ, 0 ≤ 1 + ∑ k, p k * z k
      filter_upwards [hα', heq] with z h1 h2
      rwa [← h2]
    have hpK : p ∈ K := ⟨hpA, hp⟩
    calc ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, α k * z k) ^ γ) ∂μ
        = ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, p k * z k) ^ γ) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [heq] with z hz
          rw [hz]
      _ = ENNReal.ofReal (∫ z, (1 + ∑ k, p k * z k) ^ γ ∂μ) := hofReal p hpA
      _ ≤ ENNReal.ofReal (∫ z, (1 + ∑ k, αs k * z k) ^ γ ∂μ) :=
          ENNReal.ofReal_le_ofReal (hmax hpK)
      _ = ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, αs k * z k) ^ γ) ∂μ := (hofReal αs hαsK.1).symm
end BauerleRiederMDP.RegimeSwitching.P

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace BauerleRiederMDP.RegimeSwitching.P
set_option linter.unusedSectionVars false
variable {EY : Type*} [Fintype EY] [MeasurableSpace EY] [DiscreteMeasurableSpace EY] {d : ℕ}
lemma B_rpow_le_one_add {t γ : ℝ} (ht : 0 ≤ t) (hγ0 : 0 < γ) (hγ1 : γ < 1) : t ^ γ ≤ 1 + t := by
  rcases le_total t 1 with h | h
  · have := Real.rpow_le_one ht h hγ0.le; linarith
  · have := Real.rpow_le_rpow_of_exponent_le h hγ1.le
    rw [Real.rpow_one] at this; linarith
theorem powerValue_ne_top_of_opt (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hint : Integrable (fun z : Fin d → ℝ => ∑ k, |z k|) μ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (a : Fin d → ℝ) (ha : a ∈ admFrac μ)
    (hopt : ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, a k * z k) ^ γ) ∂μ = powerValue μ γ) :
    powerValue μ γ ≠ ∞ := by
  rw [← hopt]
  apply ne_of_lt
  set A : ℝ := ∑ k, |a k|
  have hg : Integrable (fun z : Fin d → ℝ => 2 + A * ∑ k, |z k|) μ :=
    (integrable_const 2).add (hint.const_mul A)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hg.lintegral_lt_top
  have ha' : ∀ᵐ z ∂μ, 0 ≤ 1 + ∑ k, a k * z k := ha
  filter_upwards [ha'] with z hz
  apply ENNReal.ofReal_le_ofReal
  have h1 := B_rpow_le_one_add hz hγ0 hγ1
  have h2 : |∑ k, a k * z k| ≤ A * ∑ k, |z k| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun k => |a k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
      (abs_nonneg _)
  have h3 := le_abs_self (∑ k, a k * z k)
  linarith
lemma B_dReg_succ (M : RegimeMarket EY d) (i β γ : ℝ) (n : ℕ) (j : EY) :
    dReg M i β γ (n + 1) j =
      (γ ^ (-(1 - γ)⁻¹) + (β * (1 + i) ^ γ *
          (powerValue (M.Q j : Measure (Fin d → ℝ)) γ).toReal) ^ (1 - γ)⁻¹ *
        (∑ k, M.p j k * dReg M i β γ n k) ^ (1 - γ)⁻¹) ^ (1 - γ) := rfl
lemma B_gamma_rpow (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    γ * (γ ^ (-(1 - γ)⁻¹)) ^ (1 - γ) = 1 := by
  have h1 : (1 - γ) ≠ 0 := (sub_pos.2 hγ1).ne'
  rw [← Real.rpow_mul hγ0.le, neg_mul, inv_mul_cancel₀ h1, Real.rpow_neg_one,
    mul_inv_cancel₀ hγ0.ne']
theorem one_le_gamma_dReg (M : RegimeMarket EY d) (i : ℝ) (hi : 0 ≤ i) (β : ℝ) (hβ0 : 0 < β)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (n : ℕ) (j : EY) :
    1 ≤ γ * dReg M i β γ n j := by
  induction n generalizing j with
  | zero =>
    show 1 ≤ γ * (1 / γ)
    rw [mul_one_div_cancel hγ0.ne']
  | succ n ih =>
    have hpos : ∀ k, 0 < dReg M i β γ n k := by
      intro k
      by_contra h
      push Not at h
      have := mul_nonpos_of_nonneg_of_nonpos hγ0.le h
      linarith [ih k]
    rw [B_dReg_succ]
    have hD : 0 ≤ ∑ k, M.p j k * dReg M i β γ n k :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (M.p_nonneg j k) (hpos k).le)
    have hv : 0 ≤ (powerValue (M.Q j : Measure (Fin d → ℝ)) γ).toReal := ENNReal.toReal_nonneg
    have h1i : 0 < 1 + i := by linarith
    have hB : 0 ≤ β * (1 + i) ^ γ * (powerValue (M.Q j : Measure (Fin d → ℝ)) γ).toReal :=
      mul_nonneg (mul_nonneg hβ0.le (Real.rpow_nonneg h1i.le _)) hv
    have hX : 0 ≤ (β * (1 + i) ^ γ * (powerValue (M.Q j : Measure (Fin d → ℝ)) γ).toReal) ^
        (1 - γ)⁻¹ * (∑ k, M.p j k * dReg M i β γ n k) ^ (1 - γ)⁻¹ :=
      mul_nonneg (Real.rpow_nonneg hB _) (Real.rpow_nonneg hD _)
    calc (1 : ℝ) = γ * (γ ^ (-(1 - γ)⁻¹)) ^ (1 - γ) := (B_gamma_rpow γ hγ0 hγ1).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hγ0.le
        exact Real.rpow_le_rpow (Real.rpow_nonneg hγ0.le _) (by linarith) (by linarith)
lemma B_dReg_pos (M : RegimeMarket EY d) (i : ℝ) (hi : 0 ≤ i) (β : ℝ) (hβ0 : 0 < β)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (n : ℕ) (j : EY) : 0 < dReg M i β γ n j := by
  by_contra h
  push Not at h
  have := mul_nonpos_of_nonneg_of_nonpos hγ0.le h
  linarith [one_le_gamma_dReg M i hi β hβ0 γ hγ0 hγ1 n j]
lemma B_prod_eq (M : RegimeMarket EY d) (j : EY) (a : EY → ℝ) (ha : ∀ k, 0 ≤ a k)
    (h : (Fin d → ℝ) → ℝ) (hh : Measurable h) (hh0 : ∀ z, 0 ≤ h z) :
    ∫⁻ z, ENNReal.ofReal (a z.2 * h z.1)
        ∂((M.Q j : Measure (Fin d → ℝ)).prod (M.transition j : Measure EY)) =
      ∫⁻ z, ENNReal.ofReal ((∑ k, M.p j k * a k) * h z) ∂(M.Q j : Measure (Fin d → ℝ)) := by
  rw [lintegral_prod _ ?meas]
  · congr 1; funext z
    have : ((M.transition j : ProbabilityMeasure EY) : Measure EY) =
        ∑ k, ENNReal.ofReal (M.p j k) • Measure.dirac k := rfl
    rw [this, lintegral_finsetSum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac]
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
      (fun k _ => mul_nonneg (mul_nonneg (M.p_nonneg j k) (ha k)) (hh0 z))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [smul_eq_mul, ← ENNReal.ofReal_mul (M.p_nonneg j k), mul_assoc]
  · exact (measurable_from_prod_countable_left (fun k => by dsimp only; fun_prop)).aemeasurable
lemma B_int_le (Q : Measure (Fin d → ℝ)) [IsProbabilityMeasure Q] (hNA : NoArbitrageLaw Q)
    (γ : ℝ) (hγ0 : 0 < γ) (hfin : powerValue Q γ ≠ ∞) (i : ℝ) (hi : 0 ≤ i)
    (A0 : ℝ) (hA0 : 0 ≤ A0) (e : ℝ) (he : 0 ≤ e) (φ : Fin d → ℝ)
    (hφ : ∀ᵐ z ∂Q, 0 ≤ (1 + i) * (e + ∑ l, φ l * z l)) :
    ∫⁻ z, ENNReal.ofReal (A0 * ((Real.toNNReal ((1 + i) * (e + ∑ l, φ l * z l)) : ℝ)) ^ γ) ∂Q ≤
      ENNReal.ofReal (A0 * ((1 + i) * e) ^ γ * (powerValue Q γ).toReal) := by
  have h1i : 0 < 1 + i := by linarith
  rcases he.eq_or_lt with h0 | hpos
  · subst h0
    have hnn : ∀ᵐ z ∂Q, 0 ≤ ∑ l, φ l * z l := by
      filter_upwards [hφ] with z hz
      rw [zero_add] at hz
      exact (mul_nonneg_iff_of_pos_left h1i).1 hz
    have hz := hNA φ hnn
    have : ∫⁻ z, ENNReal.ofReal (A0 * ((Real.toNNReal ((1 + i) * (0 + ∑ l, φ l * z l)) : ℝ)) ^ γ)
        ∂Q = ∫⁻ _z, 0 ∂Q := by
      apply lintegral_congr_ae
      filter_upwards [hz] with z hz
      rw [hz, add_zero, mul_zero, Real.toNNReal_zero, NNReal.coe_zero,
        Real.zero_rpow hγ0.ne', mul_zero, ENNReal.ofReal_zero]
    rw [this, lintegral_zero]
    exact bot_le
  · set α : Fin d → ℝ := fun l => φ l / e with hαdef
    have key : ∀ z : Fin d → ℝ, e + ∑ l, φ l * z l = e * (1 + ∑ l, α l * z l) := by
      intro z
      rw [mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun l _ => ?_)
      simp only [hαdef]
      field_simp
    have hpe : 0 < (1 + i) * e := mul_pos h1i hpos
    have hα : ∀ᵐ z ∂Q, 0 ≤ 1 + ∑ l, α l * z l := by
      filter_upwards [hφ] with z hz
      rw [key, ← mul_assoc] at hz
      exact (mul_nonneg_iff_of_pos_left hpe).1 hz
    have hαadm : α ∈ admFrac Q := hα
    have hcongr : ∫⁻ z, ENNReal.ofReal (A0 * ((Real.toNNReal ((1 + i) * (e + ∑ l, φ l * z l)) : ℝ))
        ^ γ) ∂Q = ∫⁻ z, ENNReal.ofReal (A0 * ((1 + i) * e) ^ γ) *
          ENNReal.ofReal ((1 + ∑ l, α l * z l) ^ γ) ∂Q := by
      apply lintegral_congr_ae
      filter_upwards [hα] with z hz
      rw [key, ← mul_assoc, Real.coe_toNNReal _ (mul_nonneg hpe.le hz),
        Real.mul_rpow hpe.le hz, ← mul_assoc,
        ENNReal.ofReal_mul (mul_nonneg hA0 (Real.rpow_nonneg hpe.le _))]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul (mul_nonneg hA0 (Real.rpow_nonneg hpe.le _)) (q := (powerValue Q γ).toReal),
      ENNReal.ofReal_toReal hfin]
    gcongr
    unfold powerValue
    exact le_iSup₂ (f := fun α (_ : α ∈ admFrac Q) =>
      ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, α k * z k) ^ γ) ∂Q) α hαadm
lemma B_int_eq (Q : Measure (Fin d → ℝ)) [IsProbabilityMeasure Q]
    (γ : ℝ) (hfin : powerValue Q γ ≠ ∞) (i : ℝ) (hi : 0 ≤ i)
    (A0 : ℝ) (hA0 : 0 ≤ A0) (e : ℝ) (he : 0 ≤ e) (α : Fin d → ℝ) (hα : α ∈ admFrac Q)
    (hopt : ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, α k * z k) ^ γ) ∂Q = powerValue Q γ) :
    ∫⁻ z, ENNReal.ofReal (A0 * ((Real.toNNReal ((1 + i) * (e + ∑ l, e * α l * z l)) : ℝ)) ^ γ)
        ∂Q = ENNReal.ofReal (A0 * ((1 + i) * e) ^ γ * (powerValue Q γ).toReal) := by
  have h1i : 0 < 1 + i := by linarith
  have hpe : 0 ≤ (1 + i) * e := mul_nonneg h1i.le he
  have key : ∀ z : Fin d → ℝ, e + ∑ l, e * α l * z l = e * (1 + ∑ l, α l * z l) := by
    intro z
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun l _ => by ring)
  have hα' : ∀ᵐ z ∂Q, 0 ≤ 1 + ∑ l, α l * z l := hα
  have hcongr : ∫⁻ z, ENNReal.ofReal (A0 * ((Real.toNNReal ((1 + i) * (e + ∑ l, e * α l * z l)) :
      ℝ)) ^ γ) ∂Q = ∫⁻ z, ENNReal.ofReal (A0 * ((1 + i) * e) ^ γ) *
        ENNReal.ofReal ((1 + ∑ l, α l * z l) ^ γ) ∂Q := by
    apply lintegral_congr_ae
    filter_upwards [hα'] with z hz
    rw [key, ← mul_assoc, Real.coe_toNNReal _ (mul_nonneg hpe hz),
      Real.mul_rpow hpe hz, ← mul_assoc,
      ENNReal.ofReal_mul (mul_nonneg hA0 (Real.rpow_nonneg hpe _))]
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hopt,
    ENNReal.ofReal_mul (mul_nonneg hA0 (Real.rpow_nonneg hpe _)) (q := (powerValue Q γ).toReal),
    ENNReal.ofReal_toReal hfin]
lemma B_holder (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (K : ℝ) (hK : 0 ≤ K) (x c : ℝ)
    (hc0 : 0 ≤ c) (hcx : c ≤ x) :
    c ^ γ / γ + K * (x - c) ^ γ ≤ (γ ^ (-(1 - γ)⁻¹) + K ^ (1 - γ)⁻¹) ^ (1 - γ) * x ^ γ := by
  have h1 : 0 < 1 - γ := sub_pos.2 hγ1
  have hxc : 0 ≤ x - c := by linarith
  have hconj : Real.HolderConjugate (1 - γ)⁻¹ (1 / γ) :=
    ⟨by rw [inv_inv, one_div, inv_inv, inv_one]; ring, inv_pos.2 h1, by positivity⟩
  have H := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := ![1 / γ, K])
    (g := ![c ^ γ, (x - c) ^ γ]) hconj
    (by intro i _; fin_cases i <;> simp [hK, hγ0.le])
    (by intro i _; fin_cases i <;> simp [Real.rpow_nonneg hc0, Real.rpow_nonneg hxc])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at H
  have e1 : (c ^ γ) ^ (1 / γ) = c := by
    rw [← Real.rpow_mul hc0, mul_one_div_cancel hγ0.ne', Real.rpow_one]
  have e2 : ((x - c) ^ γ) ^ (1 / γ) = x - c := by
    rw [← Real.rpow_mul hxc, mul_one_div_cancel hγ0.ne', Real.rpow_one]
  have e3 : (1 / γ) ^ (1 - γ)⁻¹ = γ ^ (-(1 - γ)⁻¹) := by
    rw [Real.rpow_neg hγ0.le, one_div, Real.inv_rpow hγ0.le]
  have e4 : 1 / (1 - γ)⁻¹ = 1 - γ := by rw [one_div, inv_inv]
  rw [e1, e2, e3, add_sub_cancel, one_div_one_div, e4] at H
  have h5 : c ^ γ / γ = 1 / γ * c ^ γ := by ring
  have h6 : 1 / γ * c ^ γ = γ⁻¹ * c ^ γ := by ring
  linarith [H]
theorem bellman_step_le (M : RegimeMarket EY d) (i : ℝ) (hi : 0 ≤ i) (β : ℝ) (hβ0 : 0 < β)
    (hNA : ∀ j, NoArbitrageLaw (M.Q j : Measure (Fin d → ℝ)))
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hfin : ∀ j, powerValue (M.Q j : Measure (Fin d → ℝ)) γ ≠ ∞)
    (n : ℕ) (C : ℝ) (hC : 0 ≤ C) (x : ℝ≥0) (j : EY) (c : ℝ) (φ : Fin d → ℝ)
    (hc0 : 0 ≤ c) (hcx : c ≤ x)
    (hφ : ∀ᵐ z ∂(M.Q j : Measure (Fin d → ℝ)), 0 ≤ (1 + i) * ((x : ℝ) - c + ∑ l, φ l * z l)) :
    ENNReal.ofReal (C * (c ^ γ / γ)) +
      ∫⁻ z, ENNReal.ofReal (C * β * dReg M i β γ n z.2 *
          ((Real.toNNReal ((1 + i) * ((x : ℝ) - c + ∑ l, φ l * z.1 l)) : ℝ)) ^ γ)
        ∂((M.Q j : Measure (Fin d → ℝ)).prod (M.transition j : Measure EY)) ≤
      ENNReal.ofReal (C * dReg M i β γ (n + 1) j * (x : ℝ) ^ γ) := by
  have hdpos := B_dReg_pos M i hi β hβ0 γ hγ0 hγ1
  have e := B_prod_eq M j (fun k => C * β * dReg M i β γ n k)
    (fun k => mul_nonneg (mul_nonneg hC hβ0.le) (hdpos n k).le)
    (fun z => ((Real.toNNReal ((1 + i) * ((x : ℝ) - c + ∑ l, φ l * z l)) : ℝ)) ^ γ)
    (by fun_prop) (fun z => Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  try simp only at e
  rw [e]
  set D := ∑ k, M.p j k * dReg M i β γ n k with hDdef
  have hD : 0 ≤ D := Finset.sum_nonneg (fun k _ => mul_nonneg (M.p_nonneg j k) (hdpos n k).le)
  have hsum : ∑ k, M.p j k * (C * β * dReg M i β γ n k) = C * β * D := by
    rw [hDdef, Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hsum]
  have hA0 : 0 ≤ C * β * D := mul_nonneg (mul_nonneg hC hβ0.le) hD
  have hint := B_int_le (M.Q j : Measure (Fin d → ℝ)) (hNA j) γ hγ0 (hfin j) i hi (C * β * D) hA0
    ((x : ℝ) - c) (by linarith) φ hφ
  refine (add_le_add_right hint _).trans ?_
  have h1i : 0 < 1 + i := by linarith
  set v := (powerValue (M.Q j : Measure (Fin d → ℝ)) γ).toReal with hvdef
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hcγ : 0 ≤ C * (c ^ γ / γ) := mul_nonneg hC (div_nonneg (Real.rpow_nonneg hc0 _) hγ0.le)
  have hxc : 0 ≤ (x : ℝ) - c := by linarith
  rw [← ENNReal.ofReal_add hcγ
    (mul_nonneg (mul_nonneg hA0 (Real.rpow_nonneg (mul_nonneg h1i.le hxc) _)) hv)]
  apply ENNReal.ofReal_le_ofReal
  set K := β * (1 + i) ^ γ * v * D with hKdef
  have hB : 0 ≤ β * (1 + i) ^ γ * v := mul_nonneg (mul_nonneg hβ0.le (Real.rpow_nonneg h1i.le _)) hv
  have hK : 0 ≤ K := mul_nonneg hB hD
  have hH := B_holder γ hγ0 hγ1 K hK x c hc0 hcx
  have hdR : dReg M i β γ (n + 1) j = (γ ^ (-(1 - γ)⁻¹) + K ^ (1 - γ)⁻¹) ^ (1 - γ) := by
    rw [B_dReg_succ, hKdef, Real.mul_rpow hB hD]
  rw [hdR]
  calc C * (c ^ γ / γ) + C * β * D * ((1 + i) * ((x : ℝ) - c)) ^ γ * v
      = C * (c ^ γ / γ + K * ((x : ℝ) - c) ^ γ) := by
        rw [Real.mul_rpow h1i.le hxc, hKdef]; ring
    _ ≤ C * ((γ ^ (-(1 - γ)⁻¹) + K ^ (1 - γ)⁻¹) ^ (1 - γ) * (x : ℝ) ^ γ) :=
        mul_le_mul_of_nonneg_left hH hC
    _ = _ := by ring
lemma B_opt_identity (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (K : ℝ) (hK : 0 ≤ K) (x : ℝ)
    (hx : 0 ≤ x) :
    let d := (γ ^ (-(1 - γ)⁻¹) + K ^ (1 - γ)⁻¹) ^ (1 - γ)
    let c := x * (γ * d) ^ (-(1 - γ)⁻¹)
    0 ≤ c ∧ c ≤ x ∧ c ^ γ / γ + K * (x - c) ^ γ = d * x ^ γ := by
  intro d c
  have h1 : 0 < 1 - γ := sub_pos.2 hγ1
  set δ := (1 - γ)⁻¹ with hδ
  set a := γ ^ (-δ) with hadef
  set b := K ^ δ with hbdef
  have ha : 0 < a := Real.rpow_pos_of_pos hγ0 _
  have hb : 0 ≤ b := Real.rpow_nonneg hK _
  have hS : 0 < a + b := by linarith
  have hδ1 : δ * (1 - γ) = 1 := by rw [hδ, inv_mul_cancel₀ h1.ne']
  have ha1 : a ^ (1 - γ) = 1 / γ := by
    rw [hadef, ← Real.rpow_mul hγ0.le, neg_mul, hδ1, Real.rpow_neg_one, one_div]
  have hb1 : b ^ (1 - γ) = K := by
    rw [hbdef, ← Real.rpow_mul hK, hδ1, Real.rpow_one]
  have hdd : d = (a + b) ^ (1 - γ) := rfl
  have hγd : γ * d = ((a + b) / a) ^ (1 - γ) := by
    rw [hdd, Real.div_rpow hS.le ha.le, ha1]
    field_simp
  have hcfrac : (γ * d) ^ (-δ) = a / (a + b) := by
    rw [hγd, ← Real.rpow_mul (div_nonneg hS.le ha.le), mul_neg, mul_comm, hδ1, Real.rpow_neg_one,
      inv_div]
  have hc : c = x * (a / (a + b)) := by simp only [c]; rw [hcfrac]
  have hxc : x - c = x * (b / (a + b)) := by
    rw [hc]; field_simp; ring
  have hab1 : a / (a + b) ≤ 1 := (div_le_one hS).2 (by linarith)
  refine ⟨by rw [hc]; exact mul_nonneg hx (div_nonneg ha.le hS.le), by
    rw [hc]; exact mul_le_of_le_one_right hx hab1, ?_⟩
  have hpa : a ^ γ * a ^ (1 - γ) = a := by
    rw [← Real.rpow_add ha, add_sub_cancel, Real.rpow_one]
  have hpb : b ^ γ * b ^ (1 - γ) = b := by
    rw [← Real.rpow_add' hb (by norm_num), add_sub_cancel, Real.rpow_one]
  have hSγ : (a + b) ^ (1 - γ) = (a + b) / (a + b) ^ γ := by
    rw [Real.rpow_sub hS, Real.rpow_one]
  have hSγpos : 0 < (a + b) ^ γ := Real.rpow_pos_of_pos hS _
  show c ^ γ / γ + K * (x - c) ^ γ = (a + b) ^ (1 - γ) * x ^ γ
  rw [hxc, hc, Real.mul_rpow hx (div_nonneg ha.le hS.le), Real.mul_rpow hx (div_nonneg hb hS.le),
    Real.div_rpow ha.le hS.le, Real.div_rpow hb hS.le, hSγ, ← hb1]
  have hγinv : 1 / γ = a ^ (1 - γ) := ha1.symm
  rw [div_eq_mul_one_div _ γ, hγinv]
  field_simp
  rw [mul_comm (b ^ (1 - γ)) (b ^ γ), hpa, hpb]
theorem bellman_step_eq (M : RegimeMarket EY d) (i : ℝ) (hi : 0 ≤ i) (β : ℝ) (hβ0 : 0 < β)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hfin : ∀ j, powerValue (M.Q j : Measure (Fin d → ℝ)) γ ≠ ∞)
    (αstar : EY → Fin d → ℝ)
    (hopt : ∀ j, αstar j ∈ admFrac (M.Q j : Measure (Fin d → ℝ)) ∧
        ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, αstar j k * z k) ^ γ) ∂(M.Q j : Measure (Fin d → ℝ)) =
          powerValue (M.Q j : Measure (Fin d → ℝ)) γ)
    (n : ℕ) (C : ℝ) (hC : 0 ≤ C) (x : ℝ≥0) (j : EY) :
    let c : ℝ := (x : ℝ) * (γ * dReg M i β γ (n + 1) j) ^ (-(1 - γ)⁻¹)
    ENNReal.ofReal (C * (c ^ γ / γ)) +
      ∫⁻ z, ENNReal.ofReal (C * β * dReg M i β γ n z.2 *
          ((Real.toNNReal ((1 + i) * ((x : ℝ) - c + ∑ l, ((x : ℝ) - c) * αstar j l * z.1 l)) : ℝ)) ^ γ)
        ∂((M.Q j : Measure (Fin d → ℝ)).prod (M.transition j : Measure EY)) =
      ENNReal.ofReal (C * dReg M i β γ (n + 1) j * (x : ℝ) ^ γ) := by
  intro c
  have hdpos := B_dReg_pos M i hi β hβ0 γ hγ0 hγ1
  have e := B_prod_eq M j (fun k => C * β * dReg M i β γ n k)
    (fun k => mul_nonneg (mul_nonneg hC hβ0.le) (hdpos n k).le)
    (fun z => ((Real.toNNReal ((1 + i) * ((x : ℝ) - c + ∑ l, ((x : ℝ) - c) * αstar j l * z l)) :
      ℝ)) ^ γ)
    (by fun_prop) (fun z => Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  try simp only at e
  rw [e]
  set D := ∑ k, M.p j k * dReg M i β γ n k with hDdef
  have hD : 0 ≤ D := Finset.sum_nonneg (fun k _ => mul_nonneg (M.p_nonneg j k) (hdpos n k).le)
  have hsum : ∑ k, M.p j k * (C * β * dReg M i β γ n k) = C * β * D := by
    rw [hDdef, Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hsum]
  have hA0 : 0 ≤ C * β * D := mul_nonneg (mul_nonneg hC hβ0.le) hD
  have h1i : 0 < 1 + i := by linarith
  set v := (powerValue (M.Q j : Measure (Fin d → ℝ)) γ).toReal with hvdef
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  set K := β * (1 + i) ^ γ * v * D with hKdef
  have hB : 0 ≤ β * (1 + i) ^ γ * v := mul_nonneg (mul_nonneg hβ0.le (Real.rpow_nonneg h1i.le _)) hv
  have hK : 0 ≤ K := mul_nonneg hB hD
  have hdR : dReg M i β γ (n + 1) j = (γ ^ (-(1 - γ)⁻¹) + K ^ (1 - γ)⁻¹) ^ (1 - γ) := by
    rw [B_dReg_succ, hKdef, Real.mul_rpow hB hD]
  obtain ⟨hc0, hcx, hid⟩ := B_opt_identity γ hγ0 hγ1 K hK x x.2
  try simp only at hc0 hcx hid
  rw [← hdR] at hc0 hcx hid
  have hxc : 0 ≤ (x : ℝ) - c := by simp only [c]; linarith
  have hint := B_int_eq (M.Q j : Measure (Fin d → ℝ)) γ (hfin j) i hi (C * β * D) hA0
    ((x : ℝ) - c) hxc (αstar j) (hopt j).1 (hopt j).2
  rw [hint]
  have hcγ : 0 ≤ C * (c ^ γ / γ) :=
    mul_nonneg hC (div_nonneg (Real.rpow_nonneg (by simp only [c]; exact hc0) _) hγ0.le)
  rw [← ENNReal.ofReal_add hcγ
    (mul_nonneg (mul_nonneg hA0 (Real.rpow_nonneg (mul_nonneg h1i.le hxc) _)) hv)]
  congr 1
  calc C * (c ^ γ / γ) + C * β * D * ((1 + i) * ((x : ℝ) - c)) ^ γ * v
      = C * (c ^ γ / γ + K * ((x : ℝ) - c) ^ γ) := by
        rw [Real.mul_rpow h1i.le hxc, hKdef]; ring
    _ = C * (dReg M i β γ (n + 1) j * (x : ℝ) ^ γ) := by rw [hid]
    _ = _ := by ring
end BauerleRiederMDP.RegimeSwitching.P

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace BauerleRiederMDP.RegimeSwitching.P
open Finset Preorder
variable {E A Z : Type*} [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace Z]
theorem C_markov_step (M : DisturbanceMDM E A Z) (π : MarkovPolicy E A) (n : ℕ) (x : E) (k : ℕ)
    (H : (Π _ : Iic k, E) × E → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ ω, H (frestrictLe k ω, ω (k + 1)) ∂pathMeasure M π n x =
      ∫⁻ ω, ∫⁻ y, H (frestrictLe k ω, y) ∂stepKernel M π (n + k) (ω k)
        ∂pathMeasure M π n x := by
  have key := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => E) (μ₀ := Measure.dirac x)
    (κ := fun k => (stepKernel M π (n + k)).comap (fun h => h ⟨k, Finset.mem_Iic.2 le_rfl⟩)
      (measurable_pi_apply _)) (a := k)
  have hpm : pathMeasure M π n x = Kernel.trajMeasure (X := fun _ => E) (Measure.dirac x)
      (fun k => (stepKernel M π (n + k)).comap (fun h => h ⟨k, Finset.mem_Iic.2 le_rfl⟩)
        (measurable_pi_apply _)) := rfl
  rw [hpm]
  set μ := Kernel.trajMeasure (X := fun _ => E) (Measure.dirac x)
      (fun k => (stepKernel M π (n + k)).comap (fun h => h ⟨k, Finset.mem_Iic.2 le_rfl⟩)
        (measurable_pi_apply _))
  have hm1 : Measurable (fun ω : ℕ → E => (frestrictLe (π := fun _ => E) k ω, ω (k + 1))) :=
    (measurable_frestrictLe k).prodMk (measurable_pi_apply _)
  calc ∫⁻ ω, H (frestrictLe k ω, ω (k + 1)) ∂μ
      = ∫⁻ p, H p ∂(μ.map (fun ω => (frestrictLe k ω, ω (k + 1)))) :=
        (lintegral_map hH hm1).symm
    _ = ∫⁻ p, H p ∂((μ.map (frestrictLe k)) ⊗ₘ
          ((stepKernel M π (n + k)).comap (fun h => h ⟨k, Finset.mem_Iic.2 le_rfl⟩)
            (measurable_pi_apply _))) := by rw [key]
    _ = ∫⁻ h, ∫⁻ y, H (h, y) ∂((stepKernel M π (n + k)).comap
          (fun h => h ⟨k, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _) h)
          ∂(μ.map (frestrictLe k)) := Measure.lintegral_compProd hH
    _ = ∫⁻ ω, ∫⁻ y, H (frestrictLe k ω, y) ∂stepKernel M π (n + k) (ω k) ∂μ := by
        rw [lintegral_map (hH.lintegral_kernel_prod_right') (measurable_frestrictLe k)]
        rfl
theorem C_initial (M : DisturbanceMDM E A Z) (π : MarkovPolicy E A) (n : ℕ) (x : E)
    (F : E → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (ω 0) ∂pathMeasure M π n x = F x := by
  have hpm : pathMeasure M π n x = Kernel.trajMeasure (X := fun _ => E) (Measure.dirac x)
      (fun k => (stepKernel M π (n + k)).comap (fun h => h ⟨k, Finset.mem_Iic.2 le_rfl⟩)
        (measurable_pi_apply _)) := rfl
  rw [hpm]
  set μ := Kernel.trajMeasure (X := fun _ => E) (Measure.dirac x)
      (fun k => (stepKernel M π (n + k)).comap (fun h => h ⟨k, Finset.mem_Iic.2 le_rfl⟩)
        (measurable_pi_apply _))
  have hG : Measurable (fun h : Π _ : Iic 0, E => F (h ⟨0, Finset.mem_Iic.2 le_rfl⟩)) := by
    fun_prop
  calc ∫⁻ ω, F (ω 0) ∂μ
      = ∫⁻ h, F (h ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∂(μ.map (frestrictLe 0)) :=
        (lintegral_map (μ := μ) hG (measurable_frestrictLe (X := fun _ => E) 0)).symm
    _ = F x := by
        simp only [μ, Kernel.trajMeasure]
        rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
          Kernel.partialTraj_self, Measure.id_comp, lintegral_map hG (by fun_prop)]
        exact lintegral_dirac' x hF
theorem C_Iic_eq_range (k : ℕ) : Iic k = range (k + 1) := by
  ext l; simp
theorem C_step_sum (M : DisturbanceMDM E A Z) (π : MarkovPolicy E A) (x : E) (k : ℕ)
    (W : E → ℝ≥0∞) (hW : Measurable W) (ρ : ℕ → E → ℝ≥0∞) (hρ : ∀ l, Measurable (ρ l)) :
    ∫⁻ ω, ((∑ l ∈ range (k + 1), ρ l (ω l)) + W (ω (k + 1))) ∂pathMeasure M π 0 x =
      ∫⁻ ω, ((∑ l ∈ range k, ρ l (ω l)) + (ρ k (ω k) + ∫⁻ y, W y ∂stepKernel M π k (ω k)))
        ∂pathMeasure M π 0 x := by
  have hH : Measurable (fun p : (Π _ : Iic k, E) × E => (∑ l : Iic k, ρ l (p.1 l)) + W p.2) := by
    refine Measurable.add ?_ (hW.comp measurable_snd)
    refine Finset.measurable_sum _ (fun l _ => ?_)
    exact (hρ l).comp ((measurable_pi_apply l).comp measurable_fst)
  have hsum : ∀ ω : ℕ → E, (∑ l : Iic k, ρ l (frestrictLe (π := fun _ => E) k ω l)) =
      ∑ l ∈ range (k + 1), ρ l (ω l) := by
    intro ω
    rw [← C_Iic_eq_range]
    exact Finset.sum_coe_sort (Iic k) (fun l => ρ l (ω l))
  have h1 := C_markov_step M π 0 x k _ hH
  simp only [hsum, zero_add] at h1
  rw [h1]
  refine lintegral_congr (fun ω => ?_)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    Finset.sum_range_succ, add_assoc]
theorem C_verify_le (M : DisturbanceMDM E A Z) (π : MarkovPolicy E A) (x : E) (N : ℕ)
    (W : ℕ → E → ℝ≥0∞) (hW : ∀ k, Measurable (W k)) (ρ : ℕ → E → ℝ≥0∞)
    (hρ : ∀ l, Measurable (ρ l))
    (hB : ∀ k < N, ∀ s, ρ k s + ∫⁻ y, W (k + 1) y ∂stepKernel M π k s ≤ W k s) :
    ∫⁻ ω, ((∑ l ∈ range N, ρ l (ω l)) + W N (ω N)) ∂pathMeasure M π 0 x ≤ W 0 x := by
  have : ∀ k ≤ N, ∫⁻ ω, ((∑ l ∈ range k, ρ l (ω l)) + W k (ω k)) ∂pathMeasure M π 0 x ≤ W 0 x := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      rw [C_initial M π 0 x _ (hW 0)]
    | succ k ih =>
      intro hk
      rw [C_step_sum M π x k _ (hW (k + 1)) ρ hρ]
      refine le_trans (lintegral_mono (fun ω => ?_)) (ih (by omega))
      exact add_le_add_right (hB k (by omega) (ω k)) _
  exact this N le_rfl
theorem C_verify_eq (M : DisturbanceMDM E A Z) (π : MarkovPolicy E A) (x : E) (N : ℕ)
    (W : ℕ → E → ℝ≥0∞) (hW : ∀ k, Measurable (W k)) (ρ : ℕ → E → ℝ≥0∞)
    (hρ : ∀ l, Measurable (ρ l))
    (hB : ∀ k < N, ∀ s, ρ k s + ∫⁻ y, W (k + 1) y ∂stepKernel M π k s = W k s) :
    ∫⁻ ω, ((∑ l ∈ range N, ρ l (ω l)) + W N (ω N)) ∂pathMeasure M π 0 x = W 0 x := by
  have : ∀ k ≤ N, ∫⁻ ω, ((∑ l ∈ range k, ρ l (ω l)) + W k (ω k)) ∂pathMeasure M π 0 x = W 0 x := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      rw [C_initial M π 0 x _ (hW 0)]
    | succ k ih =>
      intro hk
      rw [C_step_sum M π x k _ (hW (k + 1)) ρ hρ]
      refine Eq.trans (lintegral_congr (fun ω => ?_)) (ih (by omega))
      rw [hB k (by omega) (ω k)]
  exact this N le_rfl
theorem C_policyValue_eq (M : DisturbanceMDM E A Z) (g : E → ℝ) (N : ℕ) (π : MarkovPolicy E A)
    (x : E) (hr : ∀ l < N, ∀ s, 0 ≤ M.r l (s, π.f l s)) (hg : ∀ s, 0 ≤ g s) :
    policyValue M g N π 0 x =
      ((∫⁻ ω, ((∑ l ∈ range N, ENNReal.ofReal (M.r l (ω l, π.f l (ω l)))) +
        ENNReal.ofReal (g (ω N))) ∂pathMeasure M π 0 x : ℝ≥0∞) : EReal) := by
  have hnn : ∀ ω : ℕ → E, 0 ≤ ∑ l ∈ range N, M.r l (ω l, π.f l (ω l)) + g (ω N) := fun ω =>
    add_nonneg (Finset.sum_nonneg (fun l hl => hr l (Finset.mem_range.1 hl) _)) (hg _)
  unfold policyValue eint
  simp only [Nat.sub_zero, zero_add, EReal.real_coe_toENNReal]
  have h0 : ∀ ω : ℕ → E, (-(((∑ l ∈ range N, M.r l (ω l, π.f l (ω l)) + g (ω N) : ℝ)) : EReal)).toENNReal = 0 := by
    intro ω
    apply EReal.toENNReal_of_nonpos
    rw [← EReal.coe_neg]
    exact_mod_cast neg_nonpos.2 (hnn ω)
  simp only [h0, lintegral_zero, EReal.coe_ennreal_zero, sub_zero]
  congr 2
  funext ω
  rw [ENNReal.ofReal_add (Finset.sum_nonneg (fun l hl => hr l (Finset.mem_range.1 hl) _)) (hg _),
    ENNReal.ofReal_sum_of_nonneg (fun l hl => hr l (Finset.mem_range.1 hl) _)]
end BauerleRiederMDP.RegimeSwitching.P

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace BauerleRiederMDP.RegimeSwitching.P
open Finset Preorder
section G1
variable {E A Z : Type*} [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace Z]
theorem G_step_sum (M : DisturbanceMDM E A Z) (π : MarkovPolicy E A) (n : ℕ) (x : E) (k : ℕ)
    (W : E → ℝ≥0∞) (hW : Measurable W) (ρ : ℕ → E → ℝ≥0∞) (hρ : ∀ l, Measurable (ρ l)) :
    ∫⁻ ω, ((∑ l ∈ range (k + 1), ρ l (ω l)) + W (ω (k + 1))) ∂pathMeasure M π n x =
      ∫⁻ ω, ((∑ l ∈ range k, ρ l (ω l)) + (ρ k (ω k) + ∫⁻ y, W y ∂stepKernel M π (n + k) (ω k)))
        ∂pathMeasure M π n x := by
  have hH : Measurable (fun p : (Π _ : Iic k, E) × E => (∑ l : Iic k, ρ l (p.1 l)) + W p.2) := by
    refine Measurable.add ?_ (hW.comp measurable_snd)
    refine Finset.measurable_sum _ (fun l _ => ?_)
    exact (hρ l).comp ((measurable_pi_apply l).comp measurable_fst)
  have hsum : ∀ ω : ℕ → E, (∑ l : Iic k, ρ l (frestrictLe (π := fun _ => E) k ω l)) =
      ∑ l ∈ range (k + 1), ρ l (ω l) := by
    intro ω
    rw [← C_Iic_eq_range]
    exact Finset.sum_coe_sort (Iic k) (fun l => ρ l (ω l))
  have h1 := C_markov_step M π n x k _ hH
  simp only [hsum] at h1
  rw [h1]
  refine lintegral_congr (fun ω => ?_)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    Finset.sum_range_succ, add_assoc]
theorem G_verify_le (M : DisturbanceMDM E A Z) (π : MarkovPolicy E A) (n : ℕ) (x : E) (N : ℕ)
    (W : ℕ → E → ℝ≥0∞) (hW : ∀ k, Measurable (W k)) (ρ : ℕ → E → ℝ≥0∞)
    (hρ : ∀ l, Measurable (ρ l))
    (hB : ∀ k < N, ∀ s, ρ k s + ∫⁻ y, W (k + 1) y ∂stepKernel M π (n + k) s ≤ W k s) :
    ∫⁻ ω, ((∑ l ∈ range N, ρ l (ω l)) + W N (ω N)) ∂pathMeasure M π n x ≤ W 0 x := by
  have : ∀ k ≤ N, ∫⁻ ω, ((∑ l ∈ range k, ρ l (ω l)) + W k (ω k)) ∂pathMeasure M π n x ≤ W 0 x := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      rw [C_initial M π n x _ (hW 0)]
    | succ k ih =>
      intro hk
      rw [G_step_sum M π n x k _ (hW (k + 1)) ρ hρ]
      refine le_trans (lintegral_mono (fun ω => ?_)) (ih (by omega))
      exact add_le_add_right (hB k (by omega) (ω k)) _
  exact this N le_rfl
theorem G_verify_eq (M : DisturbanceMDM E A Z) (π : MarkovPolicy E A) (n : ℕ) (x : E) (N : ℕ)
    (W : ℕ → E → ℝ≥0∞) (hW : ∀ k, Measurable (W k)) (ρ : ℕ → E → ℝ≥0∞)
    (hρ : ∀ l, Measurable (ρ l))
    (hB : ∀ k < N, ∀ s, ρ k s + ∫⁻ y, W (k + 1) y ∂stepKernel M π (n + k) s = W k s) :
    ∫⁻ ω, ((∑ l ∈ range N, ρ l (ω l)) + W N (ω N)) ∂pathMeasure M π n x = W 0 x := by
  have : ∀ k ≤ N, ∫⁻ ω, ((∑ l ∈ range k, ρ l (ω l)) + W k (ω k)) ∂pathMeasure M π n x = W 0 x := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      rw [C_initial M π n x _ (hW 0)]
    | succ k ih =>
      intro hk
      rw [G_step_sum M π n x k _ (hW (k + 1)) ρ hρ]
      refine Eq.trans (lintegral_congr (fun ω => ?_)) (ih (by omega))
      rw [hB k (by omega) (ω k)]
  exact this N le_rfl
theorem G_policyValue_eq (M : DisturbanceMDM E A Z) (g : E → ℝ) (N : ℕ) (π : MarkovPolicy E A)
    (n : ℕ) (x : E) (hr : ∀ l < N - n, ∀ s, 0 ≤ M.r (n + l) (s, π.f (n + l) s)) (hg : ∀ s, 0 ≤ g s) :
    policyValue M g N π n x =
      ((∫⁻ ω, ((∑ l ∈ range (N - n), ENNReal.ofReal (M.r (n + l) (ω l, π.f (n + l) (ω l)))) +
        ENNReal.ofReal (g (ω (N - n)))) ∂pathMeasure M π n x : ℝ≥0∞) : EReal) := by
  have hnn : ∀ ω : ℕ → E, 0 ≤ ∑ l ∈ range (N - n), M.r (n + l) (ω l, π.f (n + l) (ω l)) +
      g (ω (N - n)) := fun ω =>
    add_nonneg (Finset.sum_nonneg (fun l hl => hr l (Finset.mem_range.1 hl) _)) (hg _)
  unfold policyValue eint
  simp only [EReal.real_coe_toENNReal]
  have h0 : ∀ ω : ℕ → E, (-(((∑ l ∈ range (N - n), M.r (n + l) (ω l, π.f (n + l) (ω l)) +
      g (ω (N - n)) : ℝ)) : EReal)).toENNReal = 0 := by
    intro ω
    apply EReal.toENNReal_of_nonpos
    rw [← EReal.coe_neg]
    exact_mod_cast neg_nonpos.2 (hnn ω)
  simp only [h0, lintegral_zero, EReal.coe_ennreal_zero, sub_zero]
  congr 2
  funext ω
  rw [ENNReal.ofReal_add (Finset.sum_nonneg (fun l hl => hr l (Finset.mem_range.1 hl) _)) (hg _),
    ENNReal.ofReal_sum_of_nonneg (fun l hl => hr l (Finset.mem_range.1 hl) _)]
theorem G_stepKernel_lintegral (M : DisturbanceMDM E A Z) (π : MarkovPolicy E A) (k : ℕ) (s : E)
    (W : E → ℝ≥0∞) (hW : Measurable W) :
    ∫⁻ y, W y ∂stepKernel M π k s = ∫⁻ z, W (M.T k (s, π.f k s) z) ∂M.QZ k (s, π.f k s) := by
  have hT : Measurable (fun p : E × Z => M.T k (p.1, π.f k p.1) p.2) :=
    (M.measurable_T k).comp ((measurable_fst.prodMk ((π.measurable_f k).comp measurable_fst)).prodMk
      measurable_snd)
  have := M.isMarkovKernel_QZ k
  unfold stepKernel
  rw [Kernel.map_apply _ hT, lintegral_map hW hT, Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.comap_apply, Measure.dirac_prod]
  exact lintegral_map (f := fun a : E × Z => W (M.T k (a.1, π.f k a.1) a.2)) (hW.comp hT)
    measurable_prodMk_left
end G1
section G2
variable {d : ℕ}
theorem G_dCI_ge (i : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure (Fin d → ℝ)) (γ : ℝ) (N t : ℕ)
    (h : N ≤ t) : dCI i μ γ N t = 1 / γ := by
  unfold dCI
  simp only []
  rw [Nat.sub_eq_zero_of_le h]
  rfl
theorem G_dCI_succ (i : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure (Fin d → ℝ)) (γ : ℝ) (N t : ℕ)
    (ht : t < N) :
    dCI i μ γ N t = (γ ^ (-(1 - γ)⁻¹) + ((1 + i (t + 1)) ^ γ *
      (powerValue (μ (t + 1) : Measure (Fin d → ℝ)) γ).toReal) ^ (1 - γ)⁻¹ *
      (dCI i μ γ N (t + 1)) ^ (1 - γ)⁻¹) ^ (1 - γ) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = t + 1 + m := ⟨N - (t + 1), by omega⟩
  unfold dCI
  simp only []
  rw [show t + 1 + m - t = m + 1 by omega, show t + 1 + m - (t + 1) = m by omega]
  have e : t + 1 + m - m = t + 1 := by omega
  simp only [e]
theorem G_one_le (i : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure (Fin d → ℝ)) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (N : ℕ) (hi : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ i n) :
    ∀ t, 1 ≤ γ * dCI i μ γ N t := by
  have key : ∀ m t, N - t = m → 1 ≤ γ * dCI i μ γ N t := by
    intro m
    induction m with
    | zero =>
      intro t ht
      rw [G_dCI_ge i μ γ N t (by omega)]
      field_simp; rfl
    | succ m ih =>
      intro t ht
      have htN : t < N := by omega
      have ih' := ih (t + 1) (by omega)
      have hdpos : 0 < dCI i μ γ N (t + 1) := by
        by_contra h; push Not at h; nlinarith
      rw [G_dCI_succ i μ γ N t htN]
      have h1i : 0 ≤ 1 + i (t + 1) := by linarith [hi (t + 1) (by omega) (by omega)]
      have hX : 0 ≤ ((1 + i (t + 1)) ^ γ *
          (powerValue (μ (t + 1) : Measure (Fin d → ℝ)) γ).toReal) ^ (1 - γ)⁻¹ *
          (dCI i μ γ N (t + 1)) ^ (1 - γ)⁻¹ := by positivity
      have hg := B_gamma_rpow γ hγ0 hγ1
      have hmono : (γ ^ (-(1 - γ)⁻¹)) ^ (1 - γ) ≤ (γ ^ (-(1 - γ)⁻¹) + ((1 + i (t + 1)) ^ γ *
          (powerValue (μ (t + 1) : Measure (Fin d → ℝ)) γ).toReal) ^ (1 - γ)⁻¹ *
          (dCI i μ γ N (t + 1)) ^ (1 - γ)⁻¹) ^ (1 - γ) :=
        Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right hX) (by linarith)
      nlinarith
  exact fun t => key _ t rfl
theorem G_step_le (i : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure (Fin d → ℝ)) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (N : ℕ) (hi : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ i n) (t : ℕ) (ht : t < N)
    (hNA : NoArbitrageLaw (μ (t + 1) : Measure (Fin d → ℝ)))
    (hfin : powerValue (μ (t + 1) : Measure (Fin d → ℝ)) γ ≠ ∞)
    (x : ℝ≥0) (c : ℝ) (a : Fin d → ℝ) (hc0 : 0 ≤ c) (hcx : c ≤ x)
    (hφ : ∀ᵐ z ∂(μ (t + 1) : Measure (Fin d → ℝ)),
      0 ≤ (1 + i (t + 1)) * ((x : ℝ) - c + ∑ l, a l * z l)) :
    ENNReal.ofReal (c ^ γ / γ) + ∫⁻ z, ENNReal.ofReal (dCI i μ γ N (t + 1) *
        ((Real.toNNReal ((1 + i (t + 1)) * ((x : ℝ) - c + ∑ l, a l * z l)) : ℝ)) ^ γ)
        ∂(μ (t + 1) : Measure (Fin d → ℝ)) ≤
      ENNReal.ofReal (dCI i μ γ N t * (x : ℝ) ^ γ) := by
  have hi1 : 0 ≤ i (t + 1) := hi (t + 1) (by omega) (by omega)
  have hA := G_one_le i μ γ hγ0 hγ1 N hi (t + 1)
  have hA0 : 0 ≤ dCI i μ γ N (t + 1) := by
    by_contra h; push Not at h; nlinarith
  have hxc : 0 ≤ (x : ℝ) - c := sub_nonneg.2 hcx
  have hB := B_int_le (μ (t + 1) : Measure (Fin d → ℝ)) hNA γ hγ0 hfin (i (t + 1)) hi1
    (dCI i μ γ N (t + 1)) hA0 ((x : ℝ) - c) hxc a hφ
  set v := (powerValue (μ (t + 1) : Measure (Fin d → ℝ)) γ).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  set K := ((1 + i (t + 1)) ^ γ * v) * dCI i μ γ N (t + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  calc _ ≤ ENNReal.ofReal (c ^ γ / γ) + ENNReal.ofReal (dCI i μ γ N (t + 1) *
          ((1 + i (t + 1)) * ((x : ℝ) - c)) ^ γ * v) := add_le_add_right hB _
    _ = ENNReal.ofReal (c ^ γ / γ + K * ((x : ℝ) - c) ^ γ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [Real.mul_rpow (by linarith) hxc, hK]
        ring
    _ ≤ ENNReal.ofReal (dCI i μ γ N t * (x : ℝ) ^ γ) := by
        apply ENNReal.ofReal_le_ofReal
        have h := B_holder γ hγ0 hγ1 K hK0 x c hc0 hcx
        rw [hK, Real.mul_rpow (by positivity) hA0] at h
        rw [G_dCI_succ i μ γ N t ht]
        exact h
theorem G_coef (G δ x : ℝ) (hG : 1 ≤ G) (hδ : 0 ≤ δ) :
    x * ((G ^ δ - 1) / G ^ δ) = x - x * G ^ (-δ) ∧ 0 ≤ (G ^ δ - 1) / G ^ δ := by
  have hGd : 1 ≤ G ^ δ := Real.one_le_rpow hG hδ
  have hpos : 0 < G ^ δ := by linarith
  refine ⟨?_, div_nonneg (by linarith) hpos.le⟩
  rw [Real.rpow_neg (by linarith)]
  field_simp
theorem G_step_eq (i : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure (Fin d → ℝ)) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (N : ℕ) (hi : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ i n) (t : ℕ) (ht : t < N)
    (hfin : powerValue (μ (t + 1) : Measure (Fin d → ℝ)) γ ≠ ∞)
    (α : Fin d → ℝ) (hα : α ∈ admFrac (μ (t + 1) : Measure (Fin d → ℝ)))
    (hopt : ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, α k * z k) ^ γ) ∂(μ (t + 1) : Measure (Fin d → ℝ)) =
      powerValue (μ (t + 1) : Measure (Fin d → ℝ)) γ)
    (x : ℝ≥0) :
    ENNReal.ofReal (((x : ℝ) * (γ * dCI i μ γ N t) ^ (-(1 - γ)⁻¹)) ^ γ / γ) +
      ∫⁻ z, ENNReal.ofReal (dCI i μ γ N (t + 1) *
        ((Real.toNNReal ((1 + i (t + 1)) * ((x : ℝ) - (x : ℝ) * (γ * dCI i μ γ N t) ^ (-(1 - γ)⁻¹) +
          ∑ l, (x : ℝ) * (((γ * dCI i μ γ N t) ^ (1 - γ)⁻¹ - 1) / (γ * dCI i μ γ N t) ^ (1 - γ)⁻¹)
            * α l * z l)) : ℝ)) ^ γ)
        ∂(μ (t + 1) : Measure (Fin d → ℝ)) =
      ENNReal.ofReal (dCI i μ γ N t * (x : ℝ) ^ γ) := by
  have hi1 : 0 ≤ i (t + 1) := hi (t + 1) (by omega) (by omega)
  have hA := G_one_le i μ γ hγ0 hγ1 N hi (t + 1)
  have hA0 : 0 ≤ dCI i μ γ N (t + 1) := by
    by_contra h; push Not at h; nlinarith
  have hδ : 0 ≤ (1 - γ)⁻¹ := (inv_pos.2 (by linarith)).le
  have hx : (0 : ℝ) ≤ x := x.2
  obtain ⟨hco, -⟩ := G_coef (γ * dCI i μ γ N t) (1 - γ)⁻¹ x (G_one_le i μ γ hγ0 hγ1 N hi t) hδ
  set v := (powerValue (μ (t + 1) : Measure (Fin d → ℝ)) γ).toReal with hv
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  set K := ((1 + i (t + 1)) ^ γ * v) * dCI i μ γ N (t + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  have hdt : dCI i μ γ N t = (γ ^ (-(1 - γ)⁻¹) + K ^ (1 - γ)⁻¹) ^ (1 - γ) := by
    rw [hK, Real.mul_rpow (by positivity) hA0, G_dCI_succ i μ γ N t ht]
  have hOI := B_opt_identity γ hγ0 hγ1 K hK0 x hx
  simp only [] at hOI
  rw [← hdt] at hOI
  obtain ⟨hc0, hcx, hid⟩ := hOI
  set c := (x : ℝ) * (γ * dCI i μ γ N t) ^ (-(1 - γ)⁻¹) with hc
  have hxc : 0 ≤ (x : ℝ) - c := sub_nonneg.2 hcx
  have hI : ∫⁻ z, ENNReal.ofReal (dCI i μ γ N (t + 1) *
        ((Real.toNNReal ((1 + i (t + 1)) * ((x : ℝ) - c +
          ∑ l, (x : ℝ) * (((γ * dCI i μ γ N t) ^ (1 - γ)⁻¹ - 1) / (γ * dCI i μ γ N t) ^ (1 - γ)⁻¹)
            * α l * z l)) : ℝ)) ^ γ) ∂(μ (t + 1) : Measure (Fin d → ℝ)) =
      ENNReal.ofReal (dCI i μ γ N (t + 1) * ((1 + i (t + 1)) * ((x : ℝ) - c)) ^ γ * v) := by
    rw [← B_int_eq (μ (t + 1) : Measure (Fin d → ℝ)) γ hfin (i (t + 1)) hi1
      (dCI i μ γ N (t + 1)) hA0 ((x : ℝ) - c) hxc α hα hopt]
    refine lintegral_congr (fun z => ?_)
    rw [hco]
  rw [hI, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [← hid, Real.mul_rpow (by linarith) hxc, hK]
  ring
end G2
section G3
variable {d : ℕ}
theorem G_upper (N : ℕ) (i : ℕ → ℝ) (hi : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ i n)
    (μ : ℕ → ProbabilityMeasure (Fin d → ℝ))
    (hNA : ∀ n, 1 ≤ n → n ≤ N → NoArbitrageLaw (μ n : Measure (Fin d → ℝ)))
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hfin : ∀ t < N, powerValue (μ (t + 1) : Measure (Fin d → ℝ)) γ ≠ ∞)
    (n : ℕ) (hn : n ≤ N) (π : MarkovPolicy ℝ≥0 (ℝ × (Fin d → ℝ)))
    (hπ : π.IsAdmissible (ciModel i μ (fun c => c ^ γ / γ)) n N) (x : ℝ≥0) :
    policyValue (ciModel i μ (fun c => c ^ γ / γ)) (fun x => (x : ℝ) ^ γ / γ) N π n x ≤
      ((dCI i μ γ N n * (x : ℝ) ^ γ : ℝ) : EReal) := by
  set Mo := ciModel i μ (fun c => c ^ γ / γ) with hMo
  have hone := G_one_le i μ γ hγ0 hγ1 N hi
  have hdpos : ∀ t, 0 < dCI i μ γ N t := fun t => by
    have := hone t; by_contra h; push Not at h; nlinarith
  set W : ℕ → ℝ≥0 → ℝ≥0∞ := fun k y =>
    ENNReal.ofReal (dCI i μ γ N (n + k) * (y : ℝ) ^ γ) with hWdef
  have hW : ∀ k, Measurable (W k) := fun k => by fun_prop
  have hg : ∀ y : ℝ≥0, 0 ≤ (y : ℝ) ^ γ / γ := fun y => by positivity
  have hWN : ∀ y, W (N - n) y = ENNReal.ofReal ((y : ℝ) ^ γ / γ) := by
    intro y
    simp only [hWdef, show n + (N - n) = N by omega, G_dCI_ge i μ γ N N le_rfl]
    congr 1; ring
  have hcoe : ((W 0 x : ℝ≥0∞) : EReal) = ((dCI i μ γ N n * (x : ℝ) ^ γ : ℝ) : EReal) := by
    simp only [hWdef, add_zero]
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by have := hdpos n; positivity)]
  have hr : ∀ l < N - n, ∀ s, 0 ≤ Mo.r (n + l) (s, π.f (n + l) s) := by
    intro l hl s
    have h := (hπ (n + l) (by omega) (by omega) s).1
    show 0 ≤ (π.f (n + l) s).1 ^ γ / γ
    positivity
  rw [G_policyValue_eq Mo _ N π n x hr hg]
  have hρ : ∀ l, Measurable (fun s => ENNReal.ofReal (Mo.r (n + l) (s, π.f (n + l) s))) := by
    intro l
    show Measurable (fun s => ENNReal.ofReal ((π.f (n + l) s).1 ^ γ / γ))
    have := π.measurable_f (n + l)
    fun_prop
  have key := G_verify_le Mo π n x (N - n) W hW _ hρ ?_
  · rw [← hcoe]
    refine EReal.coe_ennreal_le_coe_ennreal_iff.2 (le_trans (le_of_eq ?_) key)
    refine lintegral_congr (fun ω => ?_)
    rw [hWN]
  · intro k hk y
    rw [G_stepKernel_lintegral Mo π (n + k) _ _ (hW (k + 1))]
    obtain ⟨h1, h2, h3⟩ := hπ (n + k) (by omega) (by omega) y
    have := G_step_le i μ γ hγ0 hγ1 N hi (n + k) (by omega) (hNA (n + k + 1) (by omega) (by omega))
      (hfin (n + k) (by omega)) y (π.f (n + k) y).1 (π.f (n + k) y).2 h1 h2 h3
    convert this using 2 <;> rfl
theorem G_opt_policy (N : ℕ) (i : ℕ → ℝ) (hi : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ i n)
    (μ : ℕ → ProbabilityMeasure (Fin d → ℝ))
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hfin : ∀ t < N, powerValue (μ (t + 1) : Measure (Fin d → ℝ)) γ ≠ ∞)
    (αstar : ℕ → Fin d → ℝ)
    (hopt : ∀ n < N, αstar n ∈ admFrac (μ (n + 1) : Measure (Fin d → ℝ)) ∧
        ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, αstar n k * z k) ^ γ) ∂(μ (n + 1) : Measure (Fin d → ℝ)) =
          powerValue (μ (n + 1) : Measure (Fin d → ℝ)) γ) :
    ∃ π : MarkovPolicy ℝ≥0 (ℝ × (Fin d → ℝ)),
      (∀ n < N, ∀ x : ℝ≥0, π.f n x =
          ((x : ℝ) * (γ * dCI i μ γ N n) ^ (-(1 - γ)⁻¹),
            fun k => (x : ℝ) * (((γ * dCI i μ γ N n) ^ (1 - γ)⁻¹ - 1) /
              (γ * dCI i μ γ N n) ^ (1 - γ)⁻¹) * αstar n k)) ∧
      π.IsAdmissible (ciModel i μ (fun c => c ^ γ / γ)) 0 N ∧
      ∀ n ≤ N, ∀ x : ℝ≥0,
        policyValue (ciModel i μ (fun c => c ^ γ / γ)) (fun x => (x : ℝ) ^ γ / γ) N π n x =
          ((dCI i μ γ N n * (x : ℝ) ^ γ : ℝ) : EReal) := by
  set Mo := ciModel i μ (fun c => c ^ γ / γ) with hMo
  have hone := G_one_le i μ γ hγ0 hγ1 N hi
  have hdpos : ∀ t, 0 < dCI i μ γ N t := fun t => by
    have := hone t; by_contra h; push Not at h; nlinarith
  have hδ : 0 ≤ (1 - γ)⁻¹ := (inv_pos.2 (by linarith)).le
  let fstar : ℕ → ℝ≥0 → ℝ × (Fin d → ℝ) := fun t x =>
    ((x : ℝ) * (γ * dCI i μ γ N t) ^ (-(1 - γ)⁻¹),
      fun k => (x : ℝ) * (((γ * dCI i μ γ N t) ^ (1 - γ)⁻¹ - 1) /
        (γ * dCI i μ γ N t) ^ (1 - γ)⁻¹) * αstar t k)
  have hfm : ∀ t, Measurable (fstar t) := fun t => by fun_prop
  let πs : MarkovPolicy ℝ≥0 (ℝ × (Fin d → ℝ)) := ⟨fstar, hfm⟩
  have hadm : πs.IsAdmissible Mo 0 N := by
    intro t _ ht x
    have hx : (0 : ℝ) ≤ x := x.2
    obtain ⟨hco, hq⟩ := G_coef (γ * dCI i μ γ N t) (1 - γ)⁻¹ x (hone t) hδ
    have hc1 : (γ * dCI i μ γ N t) ^ (-(1 - γ)⁻¹) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hone t) (by linarith)
    have hc0 : 0 ≤ (γ * dCI i μ γ N t) ^ (-(1 - γ)⁻¹) := by
      apply Real.rpow_nonneg; have := hdpos t; positivity
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ (x : ℝ) * _
      positivity
    · show (x : ℝ) * _ ≤ x
      nlinarith
    · filter_upwards [(hopt t ht).1] with z hz
      show 0 ≤ (1 + i (t + 1)) * ((x : ℝ) - (x : ℝ) * _ + ∑ l, ((x : ℝ) * _ * αstar t l) * z l)
      have e : ∑ l, ((x : ℝ) * (((γ * dCI i μ γ N t) ^ (1 - γ)⁻¹ - 1) /
          (γ * dCI i μ γ N t) ^ (1 - γ)⁻¹) * αstar t l) * z l =
          ((x : ℝ) * (((γ * dCI i μ γ N t) ^ (1 - γ)⁻¹ - 1) / (γ * dCI i μ γ N t) ^ (1 - γ)⁻¹))
            * ∑ l, αstar t l * z l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun l _ => by ring)
      rw [e, hco]
      have hxc : 0 ≤ (x : ℝ) - (x : ℝ) * (γ * dCI i μ γ N t) ^ (-(1 - γ)⁻¹) := by nlinarith
      have : (x : ℝ) - (x : ℝ) * (γ * dCI i μ γ N t) ^ (-(1 - γ)⁻¹) +
          ((x : ℝ) - (x : ℝ) * (γ * dCI i μ γ N t) ^ (-(1 - γ)⁻¹)) * ∑ l, αstar t l * z l =
          ((x : ℝ) - (x : ℝ) * (γ * dCI i μ γ N t) ^ (-(1 - γ)⁻¹)) *
            (1 + ∑ l, αstar t l * z l) := by ring
      rw [this]
      have : (0 : ℝ) ≤ 1 + i (t + 1) := by linarith [hi (t + 1) (by omega) (by omega)]
      positivity
  refine ⟨πs, fun n _ x => rfl, hadm, fun n hn x => ?_⟩
  set W : ℕ → ℝ≥0 → ℝ≥0∞ := fun k y =>
    ENNReal.ofReal (dCI i μ γ N (n + k) * (y : ℝ) ^ γ) with hWdef
  have hW : ∀ k, Measurable (W k) := fun k => by fun_prop
  have hg : ∀ y : ℝ≥0, 0 ≤ (y : ℝ) ^ γ / γ := fun y => by positivity
  have hWN : ∀ y, W (N - n) y = ENNReal.ofReal ((y : ℝ) ^ γ / γ) := by
    intro y
    simp only [hWdef, show n + (N - n) = N by omega, G_dCI_ge i μ γ N N le_rfl]
    congr 1; ring
  have hcoe : ((W 0 x : ℝ≥0∞) : EReal) = ((dCI i μ γ N n * (x : ℝ) ^ γ : ℝ) : EReal) := by
    simp only [hWdef, add_zero]
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by have := hdpos n; positivity)]
  have hr : ∀ l < N - n, ∀ s, 0 ≤ Mo.r (n + l) (s, πs.f (n + l) s) := by
    intro l hl s
    have h := (hadm (n + l) (by omega) (by omega) s).1
    show 0 ≤ (πs.f (n + l) s).1 ^ γ / γ
    positivity
  rw [G_policyValue_eq Mo _ N πs n x hr hg]
  have hρ : ∀ l, Measurable (fun s => ENNReal.ofReal (Mo.r (n + l) (s, πs.f (n + l) s))) := by
    intro l
    show Measurable (fun s => ENNReal.ofReal ((πs.f (n + l) s).1 ^ γ / γ))
    have := πs.measurable_f (n + l)
    fun_prop
  have key := G_verify_eq Mo πs n x (N - n) W hW _ hρ ?_
  · rw [← hcoe, ← key]
    congr 1
    refine lintegral_congr (fun ω => ?_)
    rw [hWN]
  · intro k hk y
    rw [G_stepKernel_lintegral Mo πs (n + k) _ _ (hW (k + 1))]
    have := G_step_eq i μ γ hγ0 hγ1 N hi (n + k) (by omega) (hfin (n + k) (by omega))
      (αstar (n + k)) (hopt (n + k) (by omega)).1 (hopt (n + k) (by omega)).2 y
    convert this using 2 <;> rfl
end G3
end BauerleRiederMDP.RegimeSwitching.P

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open BauerleRiederMDP.RegimeSwitching BauerleRiederMDP.RegimeSwitching.P

theorem solution {d : ℕ} (N : ℕ) (i : ℕ → ℝ) (hi : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ i n)
    (μ : ℕ → ProbabilityMeasure (Fin d → ℝ))
    (hR : ∀ n, 1 ≤ n → n ≤ N → ∀ᵐ z ∂(μ n : Measure (Fin d → ℝ)), ∀ k, -1 < z k)
    (hNA : ∀ n, 1 ≤ n → n ≤ N → NoArbitrageLaw (μ n : Measure (Fin d → ℝ)))
    (hint : ∀ n, 1 ≤ n → n ≤ N →
      Integrable (fun z : Fin d → ℝ => ∑ k, |z k|) (μ n : Measure (Fin d → ℝ)))
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∀ n ≤ N, ∀ x : ℝ≥0,
      valueFunction (ciModel i μ (fun c => c ^ γ / γ)) (fun x => (x : ℝ) ^ γ / γ) N n x =
        ((dCI i μ γ N n * (x : ℝ) ^ γ : ℝ) : EReal)) ∧
    (∀ n < N, ∃ α ∈ admFrac (μ (n + 1) : Measure (Fin d → ℝ)),
      ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, α k * z k) ^ γ) ∂(μ (n + 1) : Measure (Fin d → ℝ)) =
        powerValue (μ (n + 1) : Measure (Fin d → ℝ)) γ) ∧
    ∀ αstar : ℕ → Fin d → ℝ, (∀ n < N, αstar n ∈ admFrac (μ (n + 1) : Measure (Fin d → ℝ)) ∧
        ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, αstar n k * z k) ^ γ) ∂(μ (n + 1) : Measure (Fin d → ℝ)) =
          powerValue (μ (n + 1) : Measure (Fin d → ℝ)) γ) →
      ∃ π : MarkovPolicy ℝ≥0 (ℝ × (Fin d → ℝ)),
        (∀ n < N, ∀ x : ℝ≥0, π.f n x =
          ((x : ℝ) * (γ * dCI i μ γ N n) ^ (-(1 - γ)⁻¹),
            fun k => (x : ℝ) * (((γ * dCI i μ γ N n) ^ (1 - γ)⁻¹ - 1) /
              (γ * dCI i μ γ N n) ^ (1 - γ)⁻¹) * αstar n k)) ∧
        π.IsAdmissible (ciModel i μ (fun c => c ^ γ / γ)) 0 N ∧
        ∀ x : ℝ≥0,
          policyValue (ciModel i μ (fun c => c ^ γ / γ)) (fun x => (x : ℝ) ^ γ / γ) N π 0 x =
            valueFunction (ciModel i μ (fun c => c ^ γ / γ))
              (fun x => (x : ℝ) ^ γ / γ) N 0 x := by
  have hex : ∀ n < N, ∃ α ∈ admFrac (μ (n + 1) : Measure (Fin d → ℝ)),
      ∫⁻ z, ENNReal.ofReal ((1 + ∑ k, α k * z k) ^ γ) ∂(μ (n + 1) : Measure (Fin d → ℝ)) =
        powerValue (μ (n + 1) : Measure (Fin d → ℝ)) γ := fun t ht =>
    X_exists_opt _ (hNA (t + 1) (by omega) (by omega)) (hint (t + 1) (by omega) (by omega)) γ hγ0 hγ1
  have hfin : ∀ t < N, powerValue (μ (t + 1) : Measure (Fin d → ℝ)) γ ≠ ∞ := fun t ht => by
    obtain ⟨α, hα, h⟩ := hex t ht
    exact powerValue_ne_top_of_opt _ (hint (t + 1) (by omega) (by omega)) γ hγ0 hγ1 α hα h
  have hV : ∀ n ≤ N, ∀ x : ℝ≥0,
      valueFunction (ciModel i μ (fun c => c ^ γ / γ)) (fun x => (x : ℝ) ^ γ / γ) N n x =
        ((dCI i μ γ N n * (x : ℝ) ^ γ : ℝ) : EReal) := by
    intro n hn x
    choose! α hα1 hα2 using hex
    obtain ⟨πs, -, hadm, hval⟩ :=
      G_opt_policy N i hi μ γ hγ0 hγ1 hfin α (fun t ht => ⟨hα1 t ht, hα2 t ht⟩)
    unfold valueFunction
    apply le_antisymm
    · exact iSup₂_le (fun π hπ => G_upper N i hi μ hNA γ hγ0 hγ1 hfin n hn π hπ x)
    · rw [← hval n hn x]
      exact le_iSup₂_of_le πs (fun k _ hk2 => hadm k (Nat.zero_le _) hk2) le_rfl
  refine ⟨hV, hex, fun αstar hopt => ?_⟩
  obtain ⟨πs, hf, hadm, hval⟩ := G_opt_policy N i hi μ γ hγ0 hγ1 hfin αstar hopt
  exact ⟨πs, hf, hadm, fun x => by rw [hval 0 (Nat.zero_le _) x, hV 0 (Nat.zero_le _) x]⟩
