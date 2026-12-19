-- Prove2me | solution 1 for LaborFisherCE.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-19T09:25:22.164304+00:00
-- url     : https://prove2.me/submissions/e8b52589-b2c8-40ac-ad89-27c29e5c64f2

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
import Definitions.hex_f2.hex_a9.Def_LaborFisherCE_PrimalEG

namespace LF1P

open LaborFisherCE Finset Filter Topology

variable {k : ℕ}

lemma fderiv_eq_sum {f : (Fin k → ℝ) → ℝ} (x v : Fin k → ℝ) :
    fderiv ℝ f x v = ∑ ℓ, v ℓ * partialAt f x ℓ := by
  have hv : v = ∑ ℓ, v ℓ • (Pi.single ℓ (1 : ℝ) : Fin k → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

lemma euler {f : (Fin k → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hh : IsOneHomogeneous f)
    {x : Fin k → ℝ} (hx : x ∈ orthant k) : fderiv ℝ f x x = f x := by
  have hd : DifferentiableAt ℝ f x := hf.differentiable (by norm_num) x
  have hg : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h1 : HasDerivAt (fun t : ℝ => f (t • x)) (fderiv ℝ f x x) 1 := by
    have := (hd.hasFDerivAt).comp_hasDerivAt_of_eq (x := (1 : ℝ)) (f := fun t : ℝ => t • x) hg (by simp)
    exact this
  have h2 : HasDerivAt (fun t : ℝ => t * f x) (f x) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (f x)
  have h3 : (fun t : ℝ => f (t • x)) =ᶠ[𝓝 (1 : ℝ)] fun t => t * f x := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact hh x hx t ht
  exact (h1.congr_of_eventuallyEq h3.symm).unique h2

lemma grad_convex {f : (Fin k → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hc : ConvexOn ℝ (orthant k) f)
    {y z : Fin k → ℝ} (hy : y ∈ orthant k) (hz : z ∈ orthant k) :
    fderiv ℝ f y (z - y) ≤ f z - f y := by
  have hd : DifferentiableAt ℝ f y := hf.differentiable (by norm_num) y
  have hg : HasDerivAt (fun t : ℝ => y + t • (z - y)) (z - y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - y)).const_add y
  have h0 : HasDerivAt (fun t : ℝ => f (y + t • (z - y))) (fderiv ℝ f y (z - y)) 0 := by
    have := (hd.hasFDerivAt).comp_hasDerivAt_of_eq (x := (0 : ℝ))
      (f := fun t : ℝ => y + t • (z - y)) hg (by simp)
    exact this
  have ht := h0.tendsto_slope_zero_right
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  obtain ⟨ht0, ht1⟩ := ht
  have hmem := hc.2 hy hz (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring : (1 - t) + t = 1)
  have e : (1 - t) • y + t • z = y + t • (z - y) := by module
  rw [e] at hmem
  simp only [smul_eq_mul, zero_add, zero_smul, add_zero] at hmem ⊢
  rw [inv_mul_le_iff₀ ht0]
  nlinarith

lemma grad_concave {f : (Fin k → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hc : ConcaveOn ℝ (orthant k) f)
    {y z : Fin k → ℝ} (hy : y ∈ orthant k) (hz : z ∈ orthant k) :
    f z - f y ≤ fderiv ℝ f y (z - y) := by
  have h := grad_convex (f := fun w => -f w) hf.neg hc.neg hy hz
  rw [fderiv_fun_neg] at h
  simp only [ContinuousLinearMap.neg_apply] at h
  linarith

end LF1P


open LaborFisherCE Finset in
theorem solution {n m k : ℕ} (M : Market n m k) (hM : M.Standing)
    (hu : ∀ i, ContDiff ℝ 1 (M.u i) ∧ ConcaveOn ℝ (orthant k) (M.u i) ∧ IsOneHomogeneous (M.u i))
    (hd : ∀ j, ContDiff ℝ 1 (M.d j) ∧ ConvexOn ℝ (orthant k) (M.d j) ∧ IsOneHomogeneous (M.d j))
    (h3 : ∀ ℓ, ∃ i, ∀ z ∈ orthant k, 0 < partialAt (M.u i) z ℓ)
    (ub : Fin n → ℝ) (db : Fin m → ℝ) (x : Fin n → Fin k → ℝ) (y : Fin m → Fin k → ℝ)
    (β : Fin n → ℝ) (α : Fin m → ℝ) (p : Fin k → ℝ)
    (hKKT : M.PrimalEGKKT ub db x y β α p) :
    M.IsCE p x y := by
  obtain ⟨hn, hm, hk, hBpos, hEpos, hsum⟩ := hM
  obtain ⟨h1, h2, h3', h4, h5, h6, h7⟩ := hKKT
  have hβ : ∀ i, 0 < β i ∧ β i * M.u i (x i) = M.B i := by
    intro i
    obtain ⟨_, hub, h0⟩ := h1 i
    have e : β i = M.B i / ub i := by
      have := (mul_eq_zero.1 h0).resolve_left hub.ne'
      rw [neg_div] at this; linarith
    have hpos : 0 < β i := by rw [e]; exact div_pos (hBpos i) hub
    obtain ⟨_, _, h50⟩ := h5 i
    have : M.u i (x i) - ub i = 0 := (mul_eq_zero.1 h50).resolve_left hpos.ne'
    refine ⟨hpos, ?_⟩
    rw [show M.u i (x i) = ub i by linarith, e]
    exact div_mul_cancel₀ _ hub.ne'
  have hα : ∀ j, 0 < α j ∧ α j * M.d j (y j) = M.E j := by
    intro j
    obtain ⟨_, hdb, h0⟩ := h2 j
    have e : α j = M.E j / db j := by
      have := (mul_eq_zero.1 h0).resolve_left hdb.ne'
      linarith
    have hpos : 0 < α j := by rw [e]; exact div_pos (hEpos j) hdb
    obtain ⟨_, _, h60⟩ := h6 j
    have : db j - M.d j (y j) = 0 := (mul_eq_zero.1 h60).resolve_left hpos.ne'
    refine ⟨hpos, ?_⟩
    rw [show M.d j (y j) = db j by linarith, e]
    exact div_mul_cancel₀ _ hdb.ne'
  have hx0 : ∀ i, x i ∈ orthant k := fun i ℓ => (h3' i ℓ).2.1
  have hy0 : ∀ j, y j ∈ orthant k := fun j ℓ => (h4 j ℓ).2.1
  have hEu : ∀ i, M.u i (x i) = ∑ ℓ, x i ℓ * partialAt (M.u i) (x i) ℓ := fun i => by
    rw [← LF1P.fderiv_eq_sum]; exact (LF1P.euler (hu i).1 (hu i).2.2 (hx0 i)).symm
  have hEd : ∀ j, M.d j (y j) = ∑ ℓ, y j ℓ * partialAt (M.d j) (y j) ℓ := fun j => by
    rw [← LF1P.fderiv_eq_sum]; exact (LF1P.euler (hd j).1 (hd j).2.2 (hy0 j)).symm
  have hcostx : ∀ i, cost p (x i) = M.B i := fun i => by
    rw [← (hβ i).2, hEu i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have := (h3' i ℓ).2.2
    linear_combination this
  have hcosty : ∀ j, cost p (y j) = M.E j := fun j => by
    rw [← (hα j).2, hEd j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have := (h4 j ℓ).2.2
    linear_combination (-1) * this
  have ppos : ∀ ℓ, 0 < p ℓ := fun ℓ => by
    obtain ⟨i, hi⟩ := h3 ℓ
    have := hi (x i) (hx0 i)
    have h31 := (h3' i ℓ).1
    have := mul_pos (hβ i).1 this
    linarith
  refine ⟨fun ℓ => (ppos ℓ).le, fun i => ⟨⟨hx0 i, (hcostx i).le⟩, fun z hz => ?_⟩,
    fun j => ⟨⟨hy0 j, (hcosty j).ge⟩, fun z hz => ?_⟩, fun ℓ => ?_⟩
  · have hg := LF1P.grad_concave (hu i).1 (hu i).2.1 (hx0 i) hz.1
    rw [map_sub, LF1P.euler (hu i).1 (hu i).2.2 (hx0 i), LF1P.fderiv_eq_sum] at hg
    have hle : ∑ ℓ, z ℓ * (β i * partialAt (M.u i) (x i) ℓ) ≤ ∑ ℓ, z ℓ * p ℓ :=
      Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (by linarith [(h3' i ℓ).1]) (hz.1 ℓ)
    have e1 : ∑ ℓ, z ℓ * (β i * partialAt (M.u i) (x i) ℓ)
        = β i * ∑ ℓ, z ℓ * partialAt (M.u i) (x i) ℓ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ => by ring
    have e2 : ∑ ℓ, z ℓ * p ℓ = cost p z := Finset.sum_congr rfl fun ℓ _ => by ring
    have hz2 := hz.2
    have : β i * M.u i z ≤ β i * M.u i (x i) := by
      have := mul_le_mul_of_nonneg_left (show M.u i z ≤ ∑ ℓ, z ℓ * partialAt (M.u i) (x i) ℓ by linarith) (hβ i).1.le
      rw [← e1] at this
      rw [(hβ i).2]
      linarith
    exact le_of_mul_le_mul_left this (hβ i).1
  · have hg := LF1P.grad_convex (hd j).1 (hd j).2.1 (hy0 j) hz.1
    rw [map_sub, LF1P.euler (hd j).1 (hd j).2.2 (hy0 j), LF1P.fderiv_eq_sum] at hg
    have hle : ∑ ℓ, z ℓ * p ℓ ≤ ∑ ℓ, z ℓ * (α j * partialAt (M.d j) (y j) ℓ) :=
      Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (by linarith [(h4 j ℓ).1]) (hz.1 ℓ)
    have e1 : ∑ ℓ, z ℓ * (α j * partialAt (M.d j) (y j) ℓ)
        = α j * ∑ ℓ, z ℓ * partialAt (M.d j) (y j) ℓ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ => by ring
    have e2 : ∑ ℓ, z ℓ * p ℓ = cost p z := Finset.sum_congr rfl fun ℓ _ => by ring
    have hz2 := hz.2
    have : α j * M.d j (y j) ≤ α j * M.d j z := by
      have := mul_le_mul_of_nonneg_left (show ∑ ℓ, z ℓ * partialAt (M.d j) (y j) ℓ ≤ M.d j z by linarith) (hα j).1.le
      rw [← e1] at this
      rw [(hα j).2]
      linarith
    exact le_of_mul_le_mul_left this (hα j).1
  · have := (mul_eq_zero.1 (h7 ℓ).2.2).resolve_left (ppos ℓ).ne'
    linarith
