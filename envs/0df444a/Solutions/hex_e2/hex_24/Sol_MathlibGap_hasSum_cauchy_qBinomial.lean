-- Prove2me | solution 1 for MathlibGap.hasSum_cauchy_qBinomial
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-12-06T02:59:13.982456+00:00
-- url     : https://prove2.me/submissions/bd16d7d3-7ea3-43d5-bd33-1a2256485a3c

import Mathlib
import Definitions.hex_1e.hex_a5.Def_RamanujanNotebooks_shared_qPoch
import Definitions.hex_ba.hex_dc.Def_RamanujanNotebooks_shared_qPochInf

-- vendored from Solutions.Lib.QPoch
section Solutions_Lib_QPoch

/-! Shared helpers (QPoch). `import Solutions.Lib.QPoch`, then `open P2mLib.QPoch`;
`p2m check` and `p2m verify` inline this file before submitting. -/

-- extracted from Sol_MathlibGap_hasSum_cauchy_qBinomial.lean by `p2m lib extract`
noncomputable section

open RamanujanNotebooks Filter Topology

namespace P2mLib.QPoch

theorem rn_prod_one_add_le_exp (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 + x j) ≤ Real.exp (∑ j ∈ Finset.range n, x j) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod (fun j _ => by linarith [hx j]) fun j _ => by
    linarith [Real.add_one_le_exp (x j)]

theorem rn_sum_geom_le (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
  have := (summable_geometric_of_lt_one h0 h1).sum_le_tsum (Finset.range n) (fun j _ => by positivity)
  rwa [tsum_geometric_of_lt_one h0 h1, ← one_div] at this

/-- `‖(a;p)_n‖ ≤ exp (‖a‖/(1-‖p‖))`. -/
theorem rn_norm_qPoch_le (a p : ℂ) (hp : ‖p‖ < 1) (n : ℕ) :
    ‖qPoch a p n‖ ≤ Real.exp (‖a‖ / (1 - ‖p‖)) := by
  unfold qPoch
  calc ‖∏ k ∈ Finset.range n, (1 - a * p ^ k)‖ ≤ ∏ k ∈ Finset.range n, (1 + ‖a‖ * ‖p‖ ^ k) := by
        refine (norm_prod _ _).le.trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => ?_)
        calc ‖1 - a * p ^ k‖ ≤ ‖(1:ℂ)‖ + ‖a * p ^ k‖ := norm_sub_le _ _
          _ = 1 + ‖a‖ * ‖p‖ ^ k := by simp
    _ ≤ Real.exp (∑ k ∈ Finset.range n, ‖a‖ * ‖p‖ ^ k) :=
        rn_prod_one_add_le_exp (fun k => ‖a‖ * ‖p‖ ^ k) (fun k => by positivity) n
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        rw [← Finset.mul_sum, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (rn_sum_geom_le _ (norm_nonneg _) hp n) (norm_nonneg _)

theorem rn_multipliable (a p : ℂ) (hp : ‖p‖ < 1) :
    Multipliable fun k : ℕ => (1 - a * p ^ k : ℂ) := by
  simp_rw [sub_eq_add_neg]
  apply multipliable_one_add_of_summable
  simp only [norm_neg, norm_mul, norm_pow]
  exact (summable_geometric_of_lt_one (norm_nonneg _) hp).mul_left _

theorem rn_tendsto_qPoch (a p : ℂ) (hp : ‖p‖ < 1) :
    Filter.Tendsto (fun n => qPoch a p n) Filter.atTop (nhds (qPochInf a p)) :=
  (rn_multipliable a p hp).hasProd.tendsto_prod_nat

theorem rn_qPochInf_ne_zero (a p : ℂ) (hp : ‖p‖ < 1) (h : ∀ j : ℕ, 1 - a * p ^ j ≠ 0) :
    qPochInf a p ≠ 0 := by
  unfold qPochInf
  simp_rw [sub_eq_add_neg] at h ⊢
  refine tprod_one_add_ne_zero_of_summable (f := fun k : ℕ => -(a * p ^ k)) h ?_
  simp only [norm_neg, norm_mul, norm_pow]
  exact (summable_geometric_of_lt_one (norm_nonneg _) hp).mul_left _

/-- Lower bound `c ≤ ‖(a;p)_n‖` for a non-vanishing Pochhammer symbol. -/
theorem rn_qPoch_lower (a p : ℂ) (hp : ‖p‖ < 1) (h : ∀ j : ℕ, 1 - a * p ^ j ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖qPoch a p n‖ := by
  have hL := rn_qPochInf_ne_zero a p hp h
  have hne : ∀ n, qPoch a p n ≠ 0 := fun n =>
    Finset.prod_ne_zero_iff.2 fun j _ => h j
  have ht : Filter.Tendsto (fun n => ‖(qPoch a p n)⁻¹‖) Filter.atTop (nhds ‖(qPochInf a p)⁻¹‖) :=
    ((rn_tendsto_qPoch a p hp).inv₀ hL).norm
  obtain ⟨M, hM⟩ := ht.bddAbove_range
  have hM0 : 0 < M + 1 := by
    have := hM ⟨0, rfl⟩
    have h2 : 0 < ‖(qPoch a p 0)⁻¹‖ := by simpa using hne 0
    linarith
  refine ⟨1 / (M + 1), by positivity, fun n => ?_⟩
  have := hM ⟨n, rfl⟩
  simp only [norm_inv] at this
  have hpos : 0 < ‖qPoch a p n‖ := norm_pos_iff.2 (hne n)
  rw [div_le_iff₀ hM0]
  have : 1 ≤ ‖qPoch a p n‖ * (M + 1) := by
    have h3 : ‖qPoch a p n‖⁻¹ * ‖qPoch a p n‖ = 1 := inv_mul_cancel₀ hpos.ne'
    nlinarith
  linarith

theorem rn_qPoch_succ' (a p : ℂ) (k : ℕ) : qPoch a p (k + 1) = (1 - a) * qPoch (p * a) p k := by
  unfold qPoch
  rw [Finset.prod_range_succ']
  simp only [pow_zero, mul_one, pow_succ]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

end P2mLib.QPoch

end

end Solutions_Lib_QPoch

noncomputable section

open RamanujanNotebooks Filter Topology P2mLib.QPoch

section PartF
theorem rn_qPoch_succ (a p : ℂ) (n : ℕ) : qPoch a p (n + 1) = qPoch a p n * (1 - a * p ^ n) := by
  unfold qPoch; rw [Finset.prod_range_succ]

theorem rn_qPoch_zero (a p : ℂ) : qPoch a p 0 = 1 := by simp [qPoch]

section qbinom
variable (A p : ℂ)

/-- Coefficients of the `q`-binomial series. -/
def rnC (n : ℕ) : ℂ := qPoch A p n / qPoch p p n

theorem rnC_bound (hp : ‖p‖ < 1) : ∃ K : ℝ, ∀ n, ‖rnC A p n‖ ≤ K := by
  obtain ⟨c, hc, hcP⟩ := rn_qPoch_lower p p hp (fun j => by
    intro h
    have : p * p ^ j = 1 := by linear_combination -h
    have h2 : ‖p * p ^ j‖ = 1 := by rw [this]; simp
    rw [norm_mul, norm_pow] at h2
    have : ‖p‖ * ‖p‖ ^ j < 1 := by
      calc ‖p‖ * ‖p‖ ^ j ≤ ‖p‖ * 1 := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) hp.le
        _ < 1 := by simpa using hp
    linarith)
  refine ⟨Real.exp (‖A‖ / (1 - ‖p‖)) / c, fun n => ?_⟩
  unfold rnC
  rw [norm_div]
  gcongr
  · exact rn_norm_qPoch_le A p hp n
  · exact hcP n

variable {A p}

theorem rnC_summable (hp : ‖p‖ < 1) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable fun n : ℕ => rnC A p n * w ^ n := by
  obtain ⟨K, hK⟩ := rnC_bound A p hp
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hw).mul_left K)
    fun n => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hK n) (by positivity)

/-- `F(w) = ∑ c_n w^n`. -/
def rnF (A p w : ℂ) : ℂ := ∑' n : ℕ, rnC A p n * w ^ n

theorem rnC_succ (hp : ‖p‖ < 1) (n : ℕ) :
    rnC A p (n + 1) * (1 - p ^ (n + 1)) = rnC A p n * (1 - A * p ^ n) := by
  have hne : ∀ m, qPoch p p m ≠ 0 := fun m => Finset.prod_ne_zero_iff.2 fun j _ => by
    intro h
    have : p * p ^ j = 1 := by linear_combination -h
    have h2 : ‖p * p ^ j‖ = 1 := by rw [this]; simp
    rw [norm_mul, norm_pow] at h2
    have : ‖p‖ * ‖p‖ ^ j < 1 := by
      calc ‖p‖ * ‖p‖ ^ j ≤ ‖p‖ * 1 := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) hp.le
        _ < 1 := by simpa using hp
    linarith
  unfold rnC
  rw [rn_qPoch_succ, rn_qPoch_succ]
  have := hne n
  have h2 : 1 - p * p ^ n ≠ 0 := by
    have := hne (n + 1); rw [rn_qPoch_succ] at this
    exact right_ne_zero_of_mul this
  rw [pow_succ' p n]
  have h3 : 1 - p ^ n * p ≠ 0 := by rwa [mul_comm]
  field_simp

theorem rnF_rec (hp : ‖p‖ < 1) {w : ℂ} (hw : ‖w‖ < 1) :
    (1 - w) * rnF A p w = (1 - A * w) * rnF A p (p * w) := by
  have hpw : ‖p * w‖ < 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg p, norm_nonneg w]
  have h1 := rnC_summable (A := A) hp hw
  have h2 := rnC_summable (A := A) hp hpw
  have hf : HasSum (fun n : ℕ => rnC A p n * (1 - p ^ n) * w ^ n)
      (rnF A p w - rnF A p (p * w)) := by
    have := h1.hasSum.sub h2.hasSum
    have e : (fun n : ℕ => rnC A p n * (1 - p ^ n) * w ^ n)
        = fun n => rnC A p n * w ^ n - rnC A p n * (p * w) ^ n :=
      funext fun n => by rw [mul_pow]; ring
    rw [e]; exact this
  rw [← hasSum_nat_add_iff' 1] at hf
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, sub_self, mul_zero, zero_mul,
    sub_zero] at hf
  have hg : HasSum (fun n : ℕ => w * (rnC A p n * w ^ n - A * (rnC A p n * (p * w) ^ n)))
      (w * (rnF A p w - A * rnF A p (p * w))) :=
    (h1.hasSum.sub (h2.hasSum.mul_left A)).mul_left w
  have e : (fun n : ℕ => rnC A p (n + 1) * (1 - p ^ (n + 1)) * w ^ (n + 1))
      = fun n : ℕ => w * (rnC A p n * w ^ n - A * (rnC A p n * (p * w) ^ n)) := by
    funext n
    have := rnC_succ (A := A) hp n
    calc _ = (rnC A p (n + 1) * (1 - p ^ (n + 1))) * w ^ (n + 1) := by ring
      _ = _ := by rw [this]; ring
  rw [e] at hf
  have := hf.unique hg
  linear_combination this

theorem rnF_iter (hp : ‖p‖ < 1) (k : ℕ) : ∀ {w : ℂ}, ‖w‖ < 1 →
    rnF A p w * qPoch w p k = rnF A p (p ^ k * w) * qPoch (A * w) p k := by
  induction k with
  | zero => intro w _; simp [rn_qPoch_zero]
  | succ k ih =>
    intro w hw
    have hpw : ‖p * w‖ < 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg p, norm_nonneg w]
    have h1 := ih hpw
    rw [rn_qPoch_succ', rn_qPoch_succ' (A * w) p k]
    have h2 := rnF_rec (A := A) hp hw
    have e1 : p ^ k * (p * w) = p ^ (k + 1) * w := by ring
    have e2 : p * (A * w) = A * (p * w) := by ring
    rw [e1] at h1
    rw [e2]
    calc rnF A p w * ((1 - w) * qPoch (p * w) p k)
        = ((1 - w) * rnF A p w) * qPoch (p * w) p k := by ring
      _ = (1 - A * w) * (rnF A p (p * w) * qPoch (p * w) p k) := by rw [h2]; ring
      _ = _ := by rw [h1]; ring

theorem rnF_zero : rnF A p 0 = 1 := by
  unfold rnF
  rw [tsum_eq_single 0]
  · simp [rnC, rn_qPoch_zero]
  · intro n hn; simp [hn]

theorem rnF_tendsto (hp : ‖p‖ < 1) : Tendsto (fun w : ℂ => rnF A p w) (𝓝 0) (𝓝 1) := by
  obtain ⟨K, hK⟩ := rnC_bound A p hp
  have := tendsto_tsum_of_dominated_convergence
    (𝓕 := 𝓝 (0 : ℂ)) (f := fun (w : ℂ) (n : ℕ) => rnC A p n * w ^ n)
    (g := fun n => rnC A p n * 0 ^ n)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)).mul_left K)
    (fun n => ((continuous_const.mul (continuous_pow n)).tendsto 0))
    (by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0:ℝ) < 1 / 2)] with w hw n
      rw [mem_closedBall_zero_iff] at hw
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hK n) (pow_le_pow_left₀ (norm_nonneg _) hw n) (by positivity)
        ((norm_nonneg _).trans (hK n)))
  have e : ∑' n : ℕ, rnC A p n * (0 : ℂ) ^ n = 1 := by
    have := rnF_zero (A := A) (p := p)
    unfold rnF at this; exact this
  rw [e] at this
  exact this

/-- The `q`-binomial theorem (Cauchy): `∑ (a;p)_n/(p;p)_n z^n = (az;p)_∞/(z;p)_∞` for `‖p‖,‖z‖ < 1`. -/
theorem rn_qbinomial (A p z : ℂ) (hp : ‖p‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => qPoch A p n / qPoch p p n * z ^ n) (qPochInf (A * z) p / qPochInf z p) := by
  have hz0 : qPochInf z p ≠ 0 := rn_qPochInf_ne_zero z p hp fun j h => by
    have : z * p ^ j = 1 := by linear_combination -h
    have h2 : ‖z * p ^ j‖ = 1 := by rw [this]; simp
    rw [norm_mul, norm_pow] at h2
    have : ‖z‖ * ‖p‖ ^ j < 1 := by
      calc ‖z‖ * ‖p‖ ^ j ≤ ‖z‖ * 1 := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) hp.le
        _ < 1 := by simpa using hz
    linarith
  have hF : rnF A p z = qPochInf (A * z) p / qPochInf z p := by
    rw [eq_div_iff hz0]
    have hl : Tendsto (fun k : ℕ => rnF A p z * qPoch z p k) atTop (𝓝 (rnF A p z * qPochInf z p)) :=
      (rn_tendsto_qPoch z p hp).const_mul _
    have hp0 : Tendsto (fun k : ℕ => p ^ k * z) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).mul_const z
    have hr : Tendsto (fun k : ℕ => rnF A p (p ^ k * z) * qPoch (A * z) p k) atTop
        (𝓝 (1 * qPochInf (A * z) p)) :=
      ((rnF_tendsto hp).comp hp0).mul (rn_tendsto_qPoch (A * z) p hp)
    have := tendsto_nhds_unique hl (hr.congr fun k => (rnF_iter hp k hz).symm)
    rw [this, one_mul]
  rw [← hF]
  exact (rnC_summable (A := A) hp hz).hasSum
end qbinom
end PartF

/-- The infinite `q`-binomial theorem, in Mathlib's language. -/
theorem solution (a q z : ℂ) (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (∏ k ∈ Finset.range n, (1 - a * q ^ k)) /
        (∏ k ∈ Finset.range n, (1 - q ^ (k + 1))) * z ^ n)
      ((∏' k : ℕ, (1 - a * z * q ^ k)) / ∏' k : ℕ, (1 - z * q ^ k)) := by
  have h := rn_qbinomial a q z hq hz
  simp only [qPoch, qPochInf, ← pow_succ'] at h
  exact h
