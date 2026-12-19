-- Prove2me | solution 1 for KalaiVempala.Multiplicative.fpl_star_bound
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T01:59:51.742075+00:00
-- url     : https://prove2.me/submissions/03318b46-9e51-4ce3-9a13-7e8624f1c814

import Mathlib
import Definitions.hex_71.hex_db.Def_OracleRO_ApproxFPL_FPL
import Definitions.hex_f4.hex_88.Def_KalaiVempala_Multiplicative_Setting

set_option autoImplicit false
open MeasureTheory Set

namespace KVL

lemma integrable_comp_abs' (f : ℝ → ℝ) (hf : IntegrableOn f (Ioi 0)) :
    Integrable (fun x => f |x|) := by
  have h0 : IntegrableOn (fun x => f |x|) (Ioi 0) :=
    (integrableOn_congr_fun (fun x hx => by simp [abs_of_pos (show (0:ℝ) < x from hx)]) measurableSet_Ioi).2 hf
  have int_Iic : IntegrableOn (fun x ↦ f |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h0
  have := int_Iic.union h0
  rwa [Iic_union_Ioi, integrableOn_univ] at this

lemma intA (ε : ℝ) (hε : 0 < ε) :
    IntegrableOn (fun s : ℝ => ε / 2 * Real.exp (-(ε * s))) (Ioi 0) := by
  have := (integrableOn_exp_mul_Ioi (a := -ε) (by linarith) 0)
  have h2 : IntegrableOn (fun s : ℝ => ε / 2 * Real.exp (-ε * s)) (Ioi 0) := this.const_mul (ε/2)
  exact h2.congr_fun (fun s _ => by simp only [neg_mul]) measurableSet_Ioi

lemma valA (ε : ℝ) (hε : 0 < ε) : ∫ t : ℝ, ε / 2 * Real.exp (-(ε * |t|)) = 1 := by
  have := integral_comp_abs (f := fun s : ℝ => ε / 2 * Real.exp (-(ε * s)))
  rw [this, integral_const_mul]
  have h := integral_exp_mul_Ioi (a := -ε) (by linarith) 0
  simp only [mul_zero, Real.exp_zero] at h
  simp only [neg_mul] at h
  rw [h]; field_simp

/-- shifted kernel -/
noncomputable def kk (ε : ℝ) (u : ℝ) : ℝ := (Ioi (0:ℝ)).indicator (fun u => u * Real.exp (-(ε * u))) u

lemma kk_int (ε : ℝ) (hε : 0 < ε) : Integrable (kk ε) := by
  unfold kk
  rw [integrable_indicator_iff measurableSet_Ioi]
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := ε) (by norm_num) (by norm_num) hε
  refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp [neg_mul]

lemma kk_val (ε : ℝ) (hε : 0 < ε) : ∫ u, kk ε u = 1 / ε ^ 2 := by
  unfold kk
  rw [integral_indicator measurableSet_Ioi]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := ε) (by norm_num) hε
  norm_num [Real.Gamma_two] at h
  simpa using h

lemma ptw (ε τ s : ℝ) : Real.exp (-(ε * s)) * max (s - τ) 0 = Real.exp (-(ε * τ)) * kk ε (s - τ) := by
  unfold kk
  by_cases h : 0 < s - τ
  · rw [indicator_of_mem (show s - τ ∈ Ioi (0:ℝ) from h), max_eq_left h.le]
    have : Real.exp (-(ε * s)) = Real.exp (-(ε * τ)) * Real.exp (-(ε * (s - τ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  · rw [indicator_of_notMem (show s - τ ∉ Ioi (0:ℝ) from h), max_eq_right (not_lt.1 h)]; simp

lemma valB (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    ∫ t : ℝ, ε / 2 * Real.exp (-(ε * |t|)) * max (|t| - τ) 0 = Real.exp (-(ε * τ)) / ε := by
  have := integral_comp_abs (f := fun s : ℝ => ε / 2 * Real.exp (-(ε * s)) * max (s - τ) 0)
  rw [this]
  have e1 : ∀ s : ℝ, ε / 2 * Real.exp (-(ε * s)) * max (s - τ) 0
      = ε / 2 * Real.exp (-(ε * τ)) * kk ε (s - τ) := by
    intro s; rw [mul_assoc, ptw]; ring
  simp_rw [e1]
  rw [integral_const_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [integral_sub_right_eq_self (fun s => kk ε s) τ, kk_val ε hε]
    field_simp
  · intro s hs
    have : ¬ (0 < s) := hs
    have : kk ε (s - τ) = 0 := by
      unfold kk; apply indicator_of_notMem; intro h; simp at h <;> linarith [not_lt.1 this]
    rw [this]

lemma intB (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 ≤ τ) :
    Integrable (fun t : ℝ => ε / 2 * Real.exp (-(ε * |t|)) * max (|t| - τ) 0) := by
  apply integrable_comp_abs' (fun s : ℝ => ε / 2 * Real.exp (-(ε * s)) * max (s - τ) 0)
  have e1 : ∀ s : ℝ, ε / 2 * Real.exp (-(ε * s)) * max (s - τ) 0
      = ε / 2 * Real.exp (-(ε * τ)) * kk ε (s - τ) := by
    intro s; rw [mul_assoc, ptw]; ring
  simp_rw [e1]
  exact (((kk_int ε hε).comp_sub_right τ).const_mul _).integrableOn

end KVL

namespace KVL

noncomputable def gg (ε : ℝ) (t : ℝ) : ℝ := ε / 2 * Real.exp (-(ε * |t|))

lemma gg_nonneg (ε t : ℝ) (hε : 0 < ε) : 0 ≤ gg ε t := by unfold gg; positivity

lemma gg_int (ε : ℝ) (hε : 0 < ε) : Integrable (gg ε) := by
  have := integrable_comp_abs' (fun s : ℝ => ε / 2 * Real.exp (-(ε * s))) (intA ε hε)
  exact this

lemma gg_val (ε : ℝ) (hε : 0 < ε) : ∫ t, gg ε t = 1 := valA ε hε

lemma wprod (n : ℕ) (ε : ℝ) (x : Fin n → ℝ) :
    (ε / 2) ^ n * Real.exp (-(ε * ∑ i, |x i|)) = ∏ i, gg ε (x i) := by
  unfold gg
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]

noncomputable def ff (ε τ : ℝ) {n : ℕ} (i j : Fin n) (t : ℝ) : ℝ :=
  gg ε t * (if j = i then max (|t| - τ) 0 else 1)

lemma ff_int {n : ℕ} (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 ≤ τ) (i j : Fin n) :
    Integrable (ff ε τ i j) := by
  unfold ff
  by_cases h : j = i
  · simp only [h, if_true]
    exact intB ε τ hε hτ
  · simp only [h, if_false, mul_one]
    exact gg_int ε hε

lemma ff_val {n : ℕ} (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 ≤ τ) (i j : Fin n) :
    ∫ t, ff ε τ i j t = if j = i then Real.exp (-(ε * τ)) / ε else 1 := by
  unfold ff
  by_cases h : j = i
  · simp only [h, if_true]
    exact valB ε τ hε hτ
  · simp only [h, if_false, mul_one]
    exact gg_val ε hε

lemma prod_ff {n : ℕ} (ε τ : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    ∏ j, ff ε τ i j (x j) = (∏ j, gg ε (x j)) * max (|x i| - τ) 0 := by
  unfold ff
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun j => max (|x j| - τ) 0)]
  simp

lemma W_int {n : ℕ} (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun x : Fin n → ℝ => ∏ j, gg ε (x j)) := by
  have := Integrable.fintype_prod (f := fun (_ : Fin n) => gg ε) (μ := fun _ => volume)
    (fun _ => gg_int ε hε)
  simpa [volume_pi] using this

lemma W_val {n : ℕ} (ε : ℝ) (hε : 0 < ε) :
    ∫ x : Fin n → ℝ, ∏ j, gg ε (x j) = 1 := by
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin n => gg ε)]
  simp [gg_val ε hε]

lemma H_int {n : ℕ} (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 ≤ τ) (i : Fin n) :
    Integrable (fun x : Fin n → ℝ => (∏ j, gg ε (x j)) * max (|x i| - τ) 0) := by
  have := Integrable.fintype_prod (f := fun j : Fin n => ff ε τ i j) (μ := fun _ => volume)
    (fun j => ff_int ε τ hε hτ i j)
  simp_rw [prod_ff] at this
  simpa [volume_pi] using this

lemma H_val {n : ℕ} (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 ≤ τ) (i : Fin n) :
    ∫ x : Fin n → ℝ, (∏ j, gg ε (x j)) * max (|x i| - τ) 0 = Real.exp (-(ε * τ)) / ε := by
  simp_rw [← prod_ff ε τ i]
  rw [integral_fintype_prod_volume_eq_prod (fun j : Fin n => ff ε τ i j)]
  simp_rw [ff_val ε τ hε hτ i]
  rw [Finset.prod_ite_eq' Finset.univ i (fun _ => Real.exp (-(ε * τ)) / ε)]
  simp

lemma ptw_norm {n : ℕ} (τ : ℝ) (hτ : 0 ≤ τ) (x : Fin n → ℝ) :
    ‖x‖ ≤ τ + ∑ i, max (|x i| - τ) 0 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  have h1 : max (|x i| - τ) 0 ≤ ∑ j, max (|x j| - τ) 0 :=
    Finset.single_le_sum (f := fun j => max (|x j| - τ) 0) (fun j _ => le_max_right _ _)
      (Finset.mem_univ i)
  have h2 : |x i| - τ ≤ max (|x i| - τ) 0 := le_max_left _ _
  linarith

end KVL

open MeasureTheory OracleRO.ApproxFPL
namespace KalaiVempala.Multiplicative

theorem norm_bound (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∫ p, ‖p‖ ∂(laplaceLaw n ε) ≤ (1 + Real.log n) / ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [norm_of_subsingleton, integral_const, smul_zero]
    simp
    positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  set τ : ℝ := Real.log n / ε with hτdef
  have hτ : 0 ≤ τ := div_nonneg (Real.log_nonneg hn1) hε.le
  have hexp : Real.exp (-(ε * τ)) = (n:ℝ)⁻¹ := by
    rw [hτdef, mul_div_cancel₀ _ hε.ne', Real.exp_neg, Real.exp_log (by linarith)]
  unfold laplaceLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hw : ∀ x : Fin n → ℝ, (ENNReal.ofReal ((ε / 2) ^ n * Real.exp (-(ε * ∑ i, |x i|)))).toReal
      = ∏ i, KVL.gg ε (x i) := by
    intro x
    rw [ENNReal.toReal_ofReal (by positivity), KVL.wprod]
  simp_rw [hw, smul_eq_mul]
  have hR : Integrable (fun x : Fin n → ℝ =>
      τ * (∏ j, KVL.gg ε (x j)) + ∑ i, (∏ j, KVL.gg ε (x j)) * max (|x i| - τ) 0) := by
    refine Integrable.add ((KVL.W_int ε hε).const_mul τ) ?_
    exact integrable_finset_sum _ (fun i _ => KVL.H_int ε τ hε hτ i)
  have hRv : ∫ x : Fin n → ℝ, (τ * (∏ j, KVL.gg ε (x j)) +
      ∑ i, (∏ j, KVL.gg ε (x j)) * max (|x i| - τ) 0) = (1 + Real.log n) / ε := by
    rw [integral_add ((KVL.W_int ε hε).const_mul τ) (integrable_finset_sum _ (fun i _ => KVL.H_int ε τ hε hτ i)),
      integral_const_mul, KVL.W_val ε hε, integral_finset_sum _ (fun i _ => KVL.H_int ε τ hε hτ i)]
    simp_rw [KVL.H_val ε τ hε hτ, hexp]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hτdef]
    field_simp
    ring
  rw [← hRv]
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall (fun x => mul_nonneg (Finset.prod_nonneg (fun j _ => KVL.gg_nonneg ε _ hε)) (norm_nonneg _))
  · exact hR
  · refine Filter.Eventually.of_forall (fun x => ?_)
    have hW : 0 ≤ ∏ j, KVL.gg ε (x j) := Finset.prod_nonneg (fun j _ => KVL.gg_nonneg ε _ hε)
    have := KVL.ptw_norm τ hτ x
    calc (∏ j, KVL.gg ε (x j)) * ‖x‖ ≤ (∏ j, KVL.gg ε (x j)) * (τ + ∑ i, max (|x i| - τ) 0) :=
          mul_le_mul_of_nonneg_left this hW
      _ = _ := by rw [mul_add, Finset.mul_sum]; ring

end KalaiVempala.Multiplicative

namespace KalaiVempala.Multiplicative

lemma lap_prob (n : ℕ) (ε : ℝ) (hε : 0 < ε) : IsProbabilityMeasure (laplaceLaw n ε) := by
  constructor
  unfold laplaceLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hw : ∀ x : Fin n → ℝ, (ε / 2) ^ n * Real.exp (-(ε * ∑ i, |x i|)) = ∏ i, KVL.gg ε (x i) :=
    fun x => KVL.wprod n ε x
  simp_rw [hw]
  rw [← ofReal_integral_eq_lintegral_ofReal (KVL.W_int ε hε)
    (Filter.Eventually.of_forall (fun x => Finset.prod_nonneg (fun j _ => KVL.gg_nonneg ε _ hε))),
    KVL.W_val ε hε]
  simp

end KalaiVempala.Multiplicative

namespace KalaiVempala.Multiplicative
open OracleRO.ApproxFPL

lemma ps_zero {n : ℕ} (s : ℕ → Fin n → ℝ) : prefixSum s 0 = 0 := by
  simp [prefixSum]

lemma ps_succ {n : ℕ} (s : ℕ → Fin n → ℝ) (t : ℕ) : prefixSum s (t + 1) = prefixSum s t + s (t + 1) := by
  unfold prefixSum
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma btl {n : ℕ} (Dset : Set (Fin n → ℝ)) (M : (Fin n → ℝ) → (Fin n → ℝ))
    (hM : KalaiVempala.Additive.IsArgminOracle Dset M) (s : ℕ → Fin n → ℝ) (c : Fin n → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, s t ⬝ᵥ M (prefixSum s t + c)
      ≤ M (prefixSum s T + c) ⬝ᵥ (prefixSum s T + c) - M c ⬝ᵥ c := by
  induction T with
  | zero => simp [ps_zero]
  | succ T ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ps_succ]
    have h1 := (hM (prefixSum s T + c)).2 _ (hM (prefixSum s T + s (T + 1) + c)).1
    have h2 : prefixSum s T + s (T + 1) + c = (prefixSum s T + c) + s (T + 1) := by abel
    rw [h2] at h1 ⊢
    rw [dotProduct_add, dotProduct_comm (s (T + 1))] at *
    linarith

lemma btl2 {n : ℕ} (Dset : Set (Fin n → ℝ)) (M : (Fin n → ℝ) → (Fin n → ℝ))
    (hM : KalaiVempala.Additive.IsArgminOracle Dset M) (Ddiam : ℝ)
    (hD : ∀ d ∈ Dset, ∀ d' ∈ Dset, ∑ i, |d i - d' i| ≤ Ddiam)
    (s : ℕ → Fin n → ℝ) (T : ℕ) (p : Fin n → ℝ) :
    ∑ t ∈ Finset.Icc 1 T, s t ⬝ᵥ M (prefixSum s t + p)
      ≤ M (prefixSum s T) ⬝ᵥ prefixSum s T + Ddiam * ‖p‖ := by
  have h1 := btl Dset M hM s p T
  have h2 := (hM (prefixSum s T + p)).2 _ (hM (prefixSum s T)).1
  have h3 : (M (prefixSum s T) - M p) ⬝ᵥ p ≤ Ddiam * ‖p‖ := by
    have hd := hD _ (hM (prefixSum s T)).1 _ (hM p).1
    calc (M (prefixSum s T) - M p) ⬝ᵥ p = ∑ i, (M (prefixSum s T) i - M p i) * p i := rfl
      _ ≤ ∑ i, |M (prefixSum s T) i - M p i| * ‖p‖ := by
          apply Finset.sum_le_sum
          intro i _
          calc (M (prefixSum s T) i - M p i) * p i ≤ |(M (prefixSum s T) i - M p i) * p i| := le_abs_self _
            _ = |M (prefixSum s T) i - M p i| * |p i| := abs_mul _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm p i) (abs_nonneg _)
      _ = (∑ i, |M (prefixSum s T) i - M p i|) * ‖p‖ := by rw [Finset.sum_mul]
      _ ≤ Ddiam * ‖p‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  rw [sub_dotProduct] at h3
  simp only [dotProduct_add] at h2 h1
  linarith

end KalaiVempala.Multiplicative

namespace KalaiVempala.Multiplicative
open OracleRO.ApproxFPL

noncomputable def rho (n : ℕ) (ε : ℝ) (x : Fin n → ℝ) : ℝ :=
  (ε / 2) ^ n * Real.exp (-(ε * ∑ i, |x i|))

lemma rho_nonneg (n : ℕ) (ε : ℝ) (hε : 0 < ε) (x : Fin n → ℝ) : 0 ≤ rho n ε x := by
  unfold rho; positivity

lemma rho_int (n : ℕ) (ε : ℝ) (hε : 0 < ε) : Integrable (rho n ε) := by
  have := KVL.W_int (n := n) ε hε
  simp_rw [← KVL.wprod] at this
  exact this

lemma rho_meas (n : ℕ) (ε : ℝ) : Measurable (rho n ε) := by
  unfold rho; fun_prop

lemma rho_shift (n : ℕ) (ε : ℝ) (hε : 0 < ε) (v : Fin n → ℝ) (A : ℝ) (hv : ∑ i, |v i| ≤ A)
    (q : Fin n → ℝ) : rho n ε (q + v) ≤ Real.exp (ε * A) * rho n ε q := by
  unfold rho
  have h1 : ∑ i, |q i| ≤ ∑ i, |(q + v) i| + ∑ i, |v i| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [Pi.add_apply]
    have := abs_add_le (q i + v i) (-v i)
    simp only [abs_neg, add_neg_cancel_right] at this
    exact this
  have h2 : -(ε * ∑ i, |(q + v) i|) ≤ -(ε * ∑ i, |q i|) + ε * A := by nlinarith
  calc (ε / 2) ^ n * Real.exp (-(ε * ∑ i, |(q + v) i|))
      ≤ (ε / 2) ^ n * Real.exp (-(ε * ∑ i, |q i|) + ε * A) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

lemma integral_lap {n : ℕ} (ε : ℝ) (hε : 0 < ε) (f : (Fin n → ℝ) → ℝ) :
    ∫ x, f x ∂(laplaceLaw n ε) = ∫ x, rho n ε x * f x := by
  unfold laplaceLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  rfl

lemma bdd_int {n : ℕ} (ε : ℝ) (hε : 0 < ε) (g : (Fin n → ℝ) → ℝ) (hgm : Measurable g)
    (B : ℝ) (hgB : ∀ x, |g x| ≤ B) (b : Fin n → ℝ) :
    Integrable (fun x => rho n ε x * g (b + x)) := by
  refine ((rho_int n ε hε).const_mul B).mono' ?_ ?_
  · exact ((rho_meas n ε).mul (hgm.comp (measurable_const_add b))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rho_nonneg n ε hε x), mul_comm]
    exact mul_le_mul_of_nonneg_right (hgB _) (rho_nonneg n ε hε x)

lemma shift {n : ℕ} (ε : ℝ) (hε : 0 < ε) (g : (Fin n → ℝ) → ℝ) (hgm : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) (B : ℝ) (hgB : ∀ x, |g x| ≤ B) (a v : Fin n → ℝ) (A : ℝ)
    (hv : ∑ i, |v i| ≤ A) :
    ∫ p, g (a + p) ∂(laplaceLaw n ε) ≤ Real.exp (ε * A) * ∫ p, g (a + v + p) ∂(laplaceLaw n ε) := by
  rw [integral_lap ε hε, integral_lap ε hε, ← integral_const_mul]
  have e1 : ∫ x, rho n ε x * g (a + x) = ∫ q, rho n ε (q + v) * g (a + (q + v)) :=
    (integral_add_right_eq_self (fun x => rho n ε x * g (a + x)) v).symm
  rw [e1]
  apply integral_mono
  · exact (bdd_int ε hε g hgm B hgB a).comp_add_right v
  · exact (bdd_int ε hε g hgm B hgB (a + v)).const_mul _
  · intro q
    have : a + (q + v) = a + v + q := by abel
    simp only [this]
    calc rho n ε (q + v) * g (a + v + q) ≤ (Real.exp (ε * A) * rho n ε q) * g (a + v + q) :=
          mul_le_mul_of_nonneg_right (rho_shift n ε hε v A hv q) (hg0 _)
      _ = _ := by ring

lemma norm_int (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun p : Fin n → ℝ => ‖p‖) (laplaceLaw n ε) := by
  unfold laplaceLaw
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hw : ∀ x : Fin n → ℝ, (ENNReal.ofReal ((ε / 2) ^ n * Real.exp (-(ε * ∑ i, |x i|)))).toReal
      = ∏ i, KVL.gg ε (x i) := by
    intro x
    rw [ENNReal.toReal_ofReal (by positivity), KVL.wprod]
  simp_rw [hw, smul_eq_mul]
  have hR : Integrable (fun x : Fin n → ℝ =>
      (0:ℝ) * (∏ j, KVL.gg ε (x j)) + ∑ i, (∏ j, KVL.gg ε (x j)) * max (|x i| - 0) 0) := by
    refine Integrable.add ((KVL.W_int ε hε).const_mul 0) ?_
    exact integrable_finset_sum _ (fun i _ => KVL.H_int ε 0 hε le_rfl i)
  refine hR.mono' ?_ ?_
  · have : Measurable (fun x : Fin n → ℝ => (∏ i, KVL.gg ε (x i)) * ‖x‖) := by
      unfold KVL.gg; fun_prop
    exact this.aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun x => ?_)
    have hW : 0 ≤ ∏ j, KVL.gg ε (x j) := Finset.prod_nonneg (fun j _ => KVL.gg_nonneg ε _ hε)
    have := KVL.ptw_norm 0 le_rfl x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hW (norm_nonneg _))]
    calc (∏ j, KVL.gg ε (x j)) * ‖x‖ ≤ (∏ j, KVL.gg ε (x j)) * (0 + ∑ i, max (|x i| - 0) 0) :=
          mul_le_mul_of_nonneg_left this hW
      _ = _ := by rw [mul_add, Finset.mul_sum]; ring

lemma dot_bdd {n : ℕ} (Dset : Set (Fin n → ℝ)) (M : (Fin n → ℝ) → (Fin n → ℝ))
    (hM : KalaiVempala.Additive.IsArgminOracle Dset M) (Ddiam : ℝ)
    (hD : ∀ d ∈ Dset, ∀ d' ∈ Dset, ∑ i, |d i - d' i| ≤ Ddiam) (w : Fin n → ℝ) :
    ∃ B, ∀ x, |w ⬝ᵥ M x| ≤ B := by
  refine ⟨∑ i, |w i| * (|M 0 i| + Ddiam), fun x => ?_⟩
  have hb : ∀ i, |M x i| ≤ |M 0 i| + Ddiam := by
    intro i
    have h1 := hD _ (hM x).1 _ (hM 0).1
    have h2 : |M x i - M 0 i| ≤ ∑ j, |M x j - M 0 j| :=
      Finset.single_le_sum (f := fun j => |M x j - M 0 j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 : |M x i| ≤ |M x i - M 0 i| + |M 0 i| := by
      have := abs_add_le (M x i - M 0 i) (M 0 i)
      simpa using this
    linarith
  calc |w ⬝ᵥ M x| = |∑ i, w i * M x i| := rfl
    _ ≤ ∑ i, |w i * M x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |w i| * (|M 0 i| + Ddiam) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)

end KalaiVempala.Multiplicative

namespace KalaiVempala.Multiplicative
open OracleRO.ApproxFPL

lemma exp_le_lin (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + 2 * x := by
  have := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg h0]; exact h1) (by norm_num)
  have h2 := (abs_le.1 this).2
  simp [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg h0] at h2
  nlinarith

theorem main {n : ℕ} (Dset S : Set (Fin n → ℝ))
    (M : (Fin n → ℝ) → (Fin n → ℝ)) (hM : KalaiVempala.Additive.IsArgminOracle Dset M)
    (hMmeas : Measurable M)
    (Ddiam : ℝ) (hD : ∀ d ∈ Dset, ∀ d' ∈ Dset, ∑ i, |d i - d' i| ≤ Ddiam)
    (A : ℝ) (hA : ∀ x ∈ S, ∑ i, |x i| ≤ A)
    (s : ℕ → Fin n → ℝ) (T : ℕ) (hs : ∀ t ∈ Finset.Icc 1 T, s t ∈ S)
    (hDnn : ∀ d ∈ Dset, ∀ i, 0 ≤ d i) (hSnn : ∀ x ∈ S, ∀ i, 0 ≤ x i)
    (hA0 : 0 < A) (ε : ℝ) (hε0 : 0 < ε) (hεA : ε ≤ 1 / A) :
    fplStarExpectedCost M s ε T ≤
      (1 + 2 * ε * A) * (M (prefixSum s T) ⬝ᵥ prefixSum s T + Ddiam * (1 + Real.log n) / ε) := by
  haveI := lap_prob n ε hε0
  have hεA' : ε * A ≤ 1 := by
    rw [le_div_iff₀ hA0] at hεA; exact hεA
  have hexp : Real.exp (ε * A) ≤ 1 + 2 * (ε * A) := exp_le_lin _ (by positivity) hεA'
  have hDd0 : 0 ≤ Ddiam := by
    have := hD _ (hM 0).1 _ (hM 0).1
    simpa using this
  have hmeas : ∀ w : Fin n → ℝ, Measurable (fun x => w ⬝ᵥ M x) := by
    intro w
    unfold dotProduct
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact measurable_const.mul ((measurable_pi_apply i).comp hMmeas)
  have hnn : ∀ t ∈ Finset.Icc 1 T, ∀ x, 0 ≤ s t ⬝ᵥ M x := by
    intro t ht x
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hSnn _ (hs t ht) i) (hDnn _ (hM x).1 i))
  -- per-period shift
  have hper : ∀ t ∈ Finset.Icc 1 T,
      ∫ p, s t ⬝ᵥ M (prefixSum s (t - 1) + p) ∂(laplaceLaw n ε)
        ≤ Real.exp (ε * A) * ∫ p, s t ⬝ᵥ M (prefixSum s t + p) ∂(laplaceLaw n ε) := by
    intro t ht
    obtain ⟨B, hB⟩ := dot_bdd Dset M hM Ddiam hD (s t)
    have h := shift ε hε0 (fun x => s t ⬝ᵥ M x) (hmeas _) (hnn t ht) B hB (prefixSum s (t - 1))
      (s t) A (hA _ (hs t ht))
    have hp : prefixSum s t = prefixSum s (t - 1) + s t := by
      obtain ⟨h1, _⟩ := Finset.mem_Icc.1 ht
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      simpa using ps_succ s k
    rw [hp]
    exact h
  have hintg : ∀ t ∈ Finset.Icc 1 T,
      Integrable (fun p => s t ⬝ᵥ M (prefixSum s t + p)) (laplaceLaw n ε) := by
    intro t ht
    obtain ⟨B, hB⟩ := dot_bdd Dset M hM Ddiam hD (s t)
    refine Integrable.of_bound (C := B) ((hmeas _).comp (measurable_const_add _)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => ?_))
    rw [Real.norm_eq_abs]; exact hB _
  have hsum : ∑ t ∈ Finset.Icc 1 T, ∫ p, s t ⬝ᵥ M (prefixSum s t + p) ∂(laplaceLaw n ε)
      ≤ M (prefixSum s T) ⬝ᵥ prefixSum s T + Ddiam * (1 + Real.log n) / ε := by
    rw [← integral_finset_sum _ hintg]
    have hnb := norm_bound n ε hε0
    have hI : Integrable (fun p : Fin n → ℝ => M (prefixSum s T) ⬝ᵥ prefixSum s T + Ddiam * ‖p‖)
        (laplaceLaw n ε) := (integrable_const _).add ((norm_int n ε hε0).const_mul _)
    calc ∫ p, ∑ t ∈ Finset.Icc 1 T, s t ⬝ᵥ M (prefixSum s t + p) ∂(laplaceLaw n ε)
        ≤ ∫ p, (M (prefixSum s T) ⬝ᵥ prefixSum s T + Ddiam * ‖p‖) ∂(laplaceLaw n ε) :=
          integral_mono (integrable_finset_sum _ hintg) hI (fun p => btl2 Dset M hM Ddiam hD s T p)
      _ = M (prefixSum s T) ⬝ᵥ prefixSum s T + Ddiam * ∫ p, ‖p‖ ∂(laplaceLaw n ε) := by
          rw [integral_add (integrable_const _) ((norm_int n ε hε0).const_mul _), integral_const_mul]
          simp
      _ ≤ _ := by
          rw [mul_div_assoc]
          have := mul_le_mul_of_nonneg_left hnb hDd0
          linarith
  -- nonnegativity of Y
  have hP : ∀ i, 0 ≤ prefixSum s T i := by
    intro i
    unfold prefixSum
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg (fun t ht => hSnn _ (hs t ht) i)
  have hY : 0 ≤ M (prefixSum s T) ⬝ᵥ prefixSum s T + Ddiam * (1 + Real.log n) / ε := by
    have h1 : 0 ≤ M (prefixSum s T) ⬝ᵥ prefixSum s T :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hDnn _ (hM _).1 i) (hP i))
    have h2 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have : 0 ≤ Ddiam * (1 + Real.log n) / ε := by positivity
    linarith
  unfold fplStarExpectedCost
  calc ∑ t ∈ Finset.Icc 1 T, ∫ p, s t ⬝ᵥ M (prefixSum s (t - 1) + p) ∂(laplaceLaw n ε)
      ≤ ∑ t ∈ Finset.Icc 1 T, Real.exp (ε * A) *
          ∫ p, s t ⬝ᵥ M (prefixSum s t + p) ∂(laplaceLaw n ε) := Finset.sum_le_sum hper
    _ = Real.exp (ε * A) * ∑ t ∈ Finset.Icc 1 T, ∫ p, s t ⬝ᵥ M (prefixSum s t + p) ∂(laplaceLaw n ε) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (ε * A) * (M (prefixSum s T) ⬝ᵥ prefixSum s T + Ddiam * (1 + Real.log n) / ε) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ ≤ (1 + 2 * ε * A) * (M (prefixSum s T) ⬝ᵥ prefixSum s T + Ddiam * (1 + Real.log n) / ε) := by
        apply mul_le_mul_of_nonneg_right _ hY
        calc Real.exp (ε * A) ≤ 1 + 2 * (ε * A) := hexp
          _ = 1 + 2 * ε * A := by ring

end KalaiVempala.Multiplicative

open MeasureTheory OracleRO.ApproxFPL

theorem solution {n : ℕ} (Dset S : Set (Fin n → ℝ))
    (M : (Fin n → ℝ) → (Fin n → ℝ)) (hM : KalaiVempala.Additive.IsArgminOracle Dset M) (hMmeas : Measurable M)
    (Ddiam : ℝ) (hD : ∀ d ∈ Dset, ∀ d' ∈ Dset, ∑ i, |d i - d' i| ≤ Ddiam)
    (A : ℝ) (hA : ∀ x ∈ S, ∑ i, |x i| ≤ A)
    (s : ℕ → Fin n → ℝ) (T : ℕ) (hs : ∀ t ∈ Finset.Icc 1 T, s t ∈ S)
    (hDnn : ∀ d ∈ Dset, ∀ i, 0 ≤ d i) (hSnn : ∀ x ∈ S, ∀ i, 0 ≤ x i)
    (hA0 : 0 < A) (ε : ℝ) (hε0 : 0 < ε) (hεA : ε ≤ 1 / A) :
    KalaiVempala.Multiplicative.fplStarExpectedCost M s ε T ≤
      (1 + 2 * ε * A) * (M (prefixSum s T) ⬝ᵥ prefixSum s T + Ddiam * (1 + Real.log n) / ε) :=
  KalaiVempala.Multiplicative.main Dset S M hM hMmeas Ddiam hD A hA s T hs hDnn hSnn hA0 ε hε0 hεA
