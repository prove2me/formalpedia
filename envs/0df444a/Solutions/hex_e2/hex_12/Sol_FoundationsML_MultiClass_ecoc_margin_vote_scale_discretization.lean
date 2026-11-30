-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_margin_vote_scale_discretization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:41:13.107972+00:00
-- url     : https://prove2.me/submissions/b853944b-dcb5-404e-9bf5-1406691d5330

import Mathlib
import Theorems.hex_71.hex_75.Thm_MohriFoML_OnlineToBatch_hoeffding_lemma

open MeasureTheory

namespace L4Aux

theorem hoeff_fin {ι : Type*} (s : Finset ι) (q : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hs : ∑ i ∈ s, q i = 1) (Z : ι → ℝ) (lo hi : ℝ) (hlh : lo < hi)
    (hZ : ∀ i ∈ s, lo ≤ Z i ∧ Z i ≤ hi) (hmean : ∑ i ∈ s, q i * Z i = 0) (t : ℝ) (ht : 0 < t) :
    ∑ i ∈ s, q i * Real.exp (t * Z i) ≤ Real.exp (t ^ 2 * (hi - lo) ^ 2 / 8) := by
  classical
  let _ : MeasurableSpace s := ⊤
  have hsum : ∑ i : s, ENNReal.ofReal (q i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun (i : s) _ => hq i i.2)]
    rw [Finset.sum_coe_sort s (fun i => q i), hs, ENNReal.ofReal_one]
  let μ : Measure s := (PMF.ofFintype (fun i : s => ENNReal.ofReal (q i)) hsum).toMeasure
  have hint : ∀ g : ι → ℝ, ∫ i, g (i : ι) ∂μ = ∑ i ∈ s, q i * g i := by
    intro g
    rw [integral_fintype]
    swap; · exact Integrable.of_finite
    rw [← Finset.sum_coe_sort s (fun i => q i * g i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    congr 1
    simp only [μ, Measure.real]
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSpace.measurableSet_top),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq i i.2)]
  have hH := MohriFoML.OnlineToBatch.hoeffding_lemma (μ := μ) (fun i : s => Z i) lo hi
    (measurable_from_top) (by rw [hint Z]; simpa using hmean) hlh (fun i => hZ i i.2) t ht
  rw [hint (fun i => Real.exp (t * Z i))] at hH
  exact hH

/-- ψ(η, z) = (1/η) ln ((1/ℓ) Σ e^{η z_s}) -/
noncomputable def psi {ℓ : ℕ} (η : ℝ) (z : Fin ℓ → ℝ) : ℝ :=
  (1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * z s))

lemma psi_mono {ℓ : ℕ} (hℓ : 0 < ℓ) (z : Fin ℓ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    psi a z ≤ psi b z ∧ psi b z - psi a z ≤ (1 / a - 1 / b) * Real.log ℓ := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  set x : Fin ℓ → ℝ := fun s => Real.exp (a * z s) with hx
  have hxpos : ∀ s, 0 < x s := fun s => Real.exp_pos _
  set r := b / a with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ ha]; linarith
  have hxr : ∀ s, Real.exp (b * z s) = x s ^ r := by
    intro s; rw [hx, ← Real.exp_mul]; congr 1; rw [hr]; field_simp
  have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  set X := ∑ s, x s with hX
  have hXpos : 0 < X := Finset.sum_pos (fun s _ => hxpos s) hne
  set Xr := ∑ s, x s ^ r with hXr
  have hXrpos : 0 < Xr := Finset.sum_pos (fun s _ => Real.rpow_pos_of_pos (hxpos s) _) hne
  have hpa : psi a z = (1 / a) * Real.log ((1 / (ℓ : ℝ)) * X) := rfl
  have hpb : psi b z = (1 / b) * Real.log ((1 / (ℓ : ℝ)) * Xr) := by
    simp only [psi, hxr]; rfl
  -- Jensen: (mean x)^r ≤ mean x^r
  have hJ : ((1 / (ℓ : ℝ)) * X) ^ r ≤ (1 / (ℓ : ℝ)) * Xr := by
    have := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin ℓ))
      (fun _ => 1 / (ℓ : ℝ)) x (fun _ _ => by positivity)
      (by simp [Finset.card_univ, Fintype.card_fin]; field_simp) (fun s _ => (hxpos s).le) hr1
    simpa [hX, hXr, Finset.mul_sum] using this
  -- Σ x^r ≤ (Σ x)^r
  have hP : Xr ≤ X ^ r := by
    have h1 : ∀ s, x s ^ r ≤ X ^ r * (x s / X) := by
      intro s
      have hc0 : 0 < x s / X := div_pos (hxpos s) hXpos
      have hc1 : x s / X ≤ 1 := by
        rw [div_le_one hXpos]
        exact Finset.single_le_sum (fun s _ => (hxpos s).le) (Finset.mem_univ s)
      have h2 : (x s / X) ^ r ≤ (x s / X) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hc0 hc1 hr1
      rw [Real.rpow_one, Real.div_rpow (hxpos s).le hXpos.le] at h2
      have := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hXpos r).le
      rwa [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hXpos r).ne'] at this
    calc Xr ≤ ∑ s, X ^ r * (x s / X) := Finset.sum_le_sum fun s _ => h1 s
      _ = X ^ r := by rw [← Finset.mul_sum, ← Finset.sum_div, ← hX, div_self hXpos.ne', mul_one]
  have hm1 : 0 < (1 / (ℓ : ℝ)) * X := by positivity
  have hm2 : 0 < (1 / (ℓ : ℝ)) * Xr := by positivity
  constructor
  · -- r ln (mean x) ≤ ln (mean x^r)
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hm1 r) hJ
    rw [Real.log_rpow hm1] at hl
    rw [hpa, hpb, hr] at *
    have : (1 / a) * Real.log ((1 / (ℓ : ℝ)) * X) =
        (1 / b) * (b / a * Real.log ((1 / (ℓ : ℝ)) * X)) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  · have hl := Real.log_le_log hXrpos hP
    rw [Real.log_rpow hXpos] at hl
    have hl1 : Real.log (1 / (ℓ : ℝ)) = -Real.log ℓ := by rw [one_div, Real.log_inv]
    rw [hpa, hpb, Real.log_mul (by positivity) hXrpos.ne', Real.log_mul (by positivity) hXpos.ne',
      hl1]
    have hl' : (1 / b) * Real.log Xr ≤ (1 / a) * Real.log X := by
      have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 1 / b)
      calc (1 / b) * Real.log Xr ≤ 1 / b * (r * Real.log X) := this
        _ = (1 / a) * Real.log X := by rw [hr]; field_simp
    have e : (1 / b * (-Real.log ℓ + Real.log Xr)) - (1 / a * (-Real.log ℓ + Real.log X)) =
        (1 / a - 1 / b) * Real.log ℓ + ((1 / b) * Real.log Xr - (1 / a) * Real.log X) := by ring
    rw [e]; linarith

lemma psi_small {ℓ : ℕ} (hℓ : 0 < ℓ) (z : Fin ℓ → ℝ) (hz : ∀ s, |z s| ≤ 1) {η : ℝ}
    (hη : 0 < η) :
    (1 / (ℓ : ℝ)) * ∑ s, z s ≤ psi η z ∧ psi η z ≤ η / 2 + (1 / (ℓ : ℝ)) * ∑ s, z s := by
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  set zb := (1 / (ℓ : ℝ)) * ∑ s, z s with hzb
  have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  have hw1 : ∑ _s : Fin ℓ, 1 / (ℓ : ℝ) = 1 := by
    simp [Finset.card_univ, Fintype.card_fin]; field_simp
  set Sm := (1 / (ℓ : ℝ)) * ∑ s, Real.exp (η * z s) with hSm
  have hSmpos : 0 < Sm := mul_pos (by positivity) (Finset.sum_pos (fun s _ => Real.exp_pos _) hne)
  have hpsi : psi η z = (1 / η) * Real.log Sm := rfl
  constructor
  · have hJ : Real.exp (η * zb) ≤ Sm := by
      have := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ => 1 / (ℓ : ℝ))
        (p := fun s => η * z s) (fun _ _ => by positivity) hw1 (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul] at this
      have e1 : η * zb = ∑ s, 1 / (ℓ : ℝ) * (η * z s) := by
        rw [hzb, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      have e2 : Sm = ∑ s, 1 / (ℓ : ℝ) * Real.exp (η * z s) := by rw [hSm, Finset.mul_sum]
      rw [e1, e2]; exact this
    have := Real.log_le_log (Real.exp_pos _) hJ
    rw [Real.log_exp] at this
    rw [hpsi]
    have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / η)
    calc zb = 1 / η * (η * zb) := by field_simp
      _ ≤ _ := h2
  · have hH := hoeff_fin (Finset.univ : Finset (Fin ℓ)) (fun _ => 1 / (ℓ : ℝ))
      (fun _ _ => by positivity) hw1 (fun s => z s - zb) (-1 - zb) (1 - zb) (by linarith)
      (fun s _ => by have := abs_le.1 (hz s); constructor <;> linarith)
      (by rw [hzb]; simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp; ring) η hη
    have e1 : ∑ s : Fin ℓ, 1 / (ℓ : ℝ) * Real.exp (η * (z s - zb)) = Sm * Real.exp (-(η * zb)) := by
      rw [hSm, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_sub, sub_eq_add_neg, Real.exp_add]; try ring
    rw [e1] at hH
    have hH' : Sm ≤ Real.exp (η ^ 2 / 2 + η * zb) := by
      have h4 : Sm * Real.exp (-(η * zb)) ≤ Real.exp (η ^ 2 / 2) := by
        convert hH using 2; ring
      have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (η * zb)).le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h5
      rw [Real.exp_add]; exact h5
    have := Real.log_le_log hSmpos hH'
    rw [Real.log_exp] at this
    rw [hpsi]
    have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / η)
    calc 1 / η * Real.log Sm ≤ 1 / η * (η ^ 2 / 2 + η * zb) := h2
      _ = η / 2 + zb := by field_simp

end L4Aux

open L4Aux in
theorem solution (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ ⌈Real.log ℓ / (2 * ε ^ 2)⌉₊ ∧
      ∀ (Mr fx : Fin ℓ → ℝ), (∀ s, |Mr s| ≤ 1) → (∀ s, |fx s| ≤ 1) →
        |(-(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (Mr s * fx s))))) -
          (-(1 / (Real.log ℓ / (i * ε))) * Real.log ((1 / (ℓ : ℝ)) *
            ∑ s, Real.exp (-((Real.log ℓ / (i * ε)) * (Mr s * fx s)))))| ≤ ε := by
  have hℓ0 : 0 < ℓ := by omega
  have hlog : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ))
  set N := ⌈Real.log ℓ / (2 * ε ^ 2)⌉₊ with hN
  have hNge : Real.log ℓ / (2 * ε ^ 2) ≤ N := Nat.le_ceil _
  have hNpos : 0 < N := Nat.ceil_pos.2 (by positivity)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  -- reduce ν to ψ
  have hred : ∀ (t : ℝ) (Mr fx : Fin ℓ → ℝ), (-(1 / t) * Real.log ((1 / (ℓ : ℝ)) *
      ∑ s, Real.exp (-(t * (Mr s * fx s))))) = -psi t (fun s => -(Mr s * fx s)) := by
    intro t Mr fx; simp only [psi]; ring_nf
  have hzb : ∀ (Mr fx : Fin ℓ → ℝ), (∀ s, |Mr s| ≤ 1) → (∀ s, |fx s| ≤ 1) →
      ∀ s, |(fun s => -(Mr s * fx s)) s| ≤ 1 := by
    intro Mr fx h1 h2 s
    simp only [abs_neg, abs_mul]
    calc |Mr s| * |fx s| ≤ 1 * 1 := mul_le_mul (h1 s) (h2 s) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  by_cases hcase : Real.log ℓ / (N * ε) ≤ η
  · -- large η
    set i := ⌈Real.log ℓ / (η * ε)⌉₊ with hi
    have hipos : 0 < i := Nat.ceil_pos.2 (by positivity)
    have hiR : (0 : ℝ) < i := by exact_mod_cast hipos
    have hiN : i ≤ N := by
      rw [hi]; apply Nat.ceil_le.2
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hcase
      linarith
    have hige : Real.log ℓ / (η * ε) ≤ i := Nat.le_ceil _
    have hilt : (i : ℝ) < Real.log ℓ / (η * ε) + 1 := Nat.ceil_lt_add_one (by positivity)
    refine ⟨i, hipos, hiN, fun Mr fx h1 h2 => ?_⟩
    set eh := Real.log ℓ / (i * ε) with heh
    have hehpos : 0 < eh := by positivity
    have heh_le : eh ≤ η := by
      rw [heh, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hige
      linarith
    rw [hred, hred]
    obtain ⟨hm1, hm2⟩ := psi_mono hℓ0 (fun s => -(Mr s * fx s)) hehpos heh_le
    have hbd : (1 / eh - 1 / η) * Real.log ℓ ≤ ε := by
      have e1 : 1 / eh * Real.log ℓ = i * ε := by rw [heh]; field_simp
      have e2 : Real.log ℓ / η = (Real.log ℓ / (η * ε)) * ε := by field_simp
      have : (1 / eh - 1 / η) * Real.log ℓ = i * ε - Real.log ℓ / η := by
        rw [sub_mul, e1]; ring
      rw [this, e2]
      nlinarith
    rw [abs_le]; constructor <;> linarith
  · -- small η
    push Not at hcase
    refine ⟨N, hNpos, le_rfl, fun Mr fx h1 h2 => ?_⟩
    set eh := Real.log ℓ / (N * ε) with heh
    have hehpos : 0 < eh := by positivity
    have heh2 : eh / 2 ≤ ε := by
      rw [heh, div_div, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hNge
      nlinarith
    rw [hred, hred]
    have z1 := psi_small hℓ0 _ (hzb Mr fx h1 h2) hη
    have z2 := psi_small hℓ0 _ (hzb Mr fx h1 h2) hehpos
    rw [abs_le]; constructor <;> linarith
