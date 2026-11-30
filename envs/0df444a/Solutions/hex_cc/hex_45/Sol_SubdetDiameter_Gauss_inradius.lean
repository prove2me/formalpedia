-- Prove2me | solution 1 for SubdetDiameter.Gauss.inradius
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:48:12.576761+00:00
-- url     : https://prove2.me/submissions/3a5cbc03-e694-4d3c-991f-ed5638456d4f

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
import Theorems.hex_fe.hex_43.Thm_SubdetDiameter_Gauss_tight_basis
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Matrix
namespace SubdetDiameter.Gauss.Aux_inradius
lemma adj_entry_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ)
    (hΔ : SubdetDiameter.Polytope.SubdetBound A Δ) (hΔ1 : 1 ≤ Δ) (r : Fin n → Fin m)
    (i j : Fin n) : |(adjugate (A.submatrix r id)) i j| ≤ Δ := by
  cases n with
  | zero => exact i.elim0
  | succ k =>
    rw [adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      submatrix_submatrix]
    cases k with
    | zero => rw [det_isEmpty]; simp; exact_mod_cast hΔ1
    | succ l => exact hΔ (l + 1) (by omega) _ _
lemma norm_le_of_entries {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ j, |WithLp.ofLp w j| ≤ D) : ‖w‖ ≤ Real.sqrt n * D := by
  rw [EuclideanSpace.norm_eq]
  have : ∑ j, ‖WithLp.ofLp w j‖ ^ 2 ≤ (n : ℝ) * D ^ 2 := by
    calc ∑ j, ‖WithLp.ofLp w j‖ ^ 2 ≤ ∑ _j : Fin n, D ^ 2 := by
          apply Finset.sum_le_sum; intro j _
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
      _ = (n : ℝ) * D ^ 2 := by simp
  calc Real.sqrt (∑ j, ‖WithLp.ofLp w j‖ ^ 2) ≤ Real.sqrt ((n : ℝ) * D ^ 2) :=
        Real.sqrt_le_sqrt this
    _ = Real.sqrt n * D := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hD]
end SubdetDiameter.Gauss.Aux_inradius
open SubdetDiameter.Gauss.Aux_inradius in
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) (Δ : ℕ)
    (hΔ : SubdetDiameter.Polytope.SubdetBound A Δ) (hn : 1 ≤ n)
    (v : EuclideanSpace ℝ (Fin n))
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b)) :
    1 ≤ Δ ∧ ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧
      Metric.ball u (1 / ((n : ℝ) ^ 2 * (Δ : ℝ) ^ 2)) ⊆
        FirstOrderOpt.ConvexTheory.normalCone
          (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v := by
  classical
  obtain ⟨r, htight, hdet⟩ := SubdetDiameter.Gauss.tight_basis A b v hv
  set a := SubdetDiameter.Polytope.rowVec A with ha
  have hent : ∀ i j, |(A i j : ℝ)| ≤ Δ := by
    intro i j
    have := hΔ 1 le_rfl (fun _ => i) (fun _ => j)
    rw [Matrix.det_unique] at this
    simp only [submatrix_apply] at this
    exact_mod_cast this
  set M := A.submatrix r id with hM
  have hdabs : 1 ≤ |M.det| := Int.one_le_abs hdet
  have hdle : |M.det| ≤ Δ := hΔ n hn r id
  have hΔ1 : 1 ≤ Δ := by exact_mod_cast hdabs.trans hdle
  refine ⟨hΔ1, ?_⟩
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set Mr : Matrix (Fin n) (Fin n) ℝ := M.map (fun x : ℤ => (x : ℝ)) with hMr
  set dr : ℝ := Mr.det with hdr_def
  have hdr : dr = (M.det : ℝ) := (Int.cast_det M).symm
  have hdr1 : 1 ≤ |dr| := by rw [hdr]; exact_mod_cast hdabs
  have hdr0 : dr ≠ 0 := by intro h; rw [h] at hdr1; norm_num at hdr1
  set Nr := Mr.adjugate with hNr
  have hNmap : Nr = (adjugate M).map (fun x : ℤ => (x : ℝ)) := by
    have := (Int.castRingHom ℝ).map_adjugate M
    simp only [RingHom.mapMatrix_apply] at this
    rw [hNr, hMr]; exact this.symm
  have hN : ∀ i j, |Nr i j| ≤ Δ := by
    intro i j
    rw [hNmap, map_apply]
    exact_mod_cast adj_entry_bound A Δ hΔ hΔ1 r i j
  have hin : ∀ x y : EuclideanSpace ℝ (Fin n), ⟪x, y⟫ = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
    intro x y; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
  have hrow : ∀ k, WithLp.ofLp (a (r k)) = Mr k := by
    intro k; funext j; simp [ha, hMr, hM, SubdetDiameter.Polytope.rowVec]
  let lam : EuclideanSpace ℝ (Fin n) → Fin n → ℝ := fun x => dr⁻¹ • (WithLp.ofLp x ᵥ* Nr)
  have hI1 : ∀ x, lam x ᵥ* Mr = WithLp.ofLp x := by
    intro x
    simp only [lam, smul_vecMul, vecMul_vecMul, hNr, adjugate_mul, vecMul_smul, vecMul_one]
    rw [smul_smul, inv_mul_cancel₀ hdr0, one_smul]
  have hsub : ∀ x y, lam (x - y) = lam x - lam y := by
    intro x y; simp only [lam, WithLp.ofLp_sub, sub_vecMul, smul_sub]
  have hbound : ∀ x k, |lam x k| ≤ Real.sqrt n * Δ * ‖x‖ := by
    intro x k
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j => Nr j k)
    have hw : ‖w‖ ≤ Real.sqrt n * Δ := norm_le_of_entries w Δ hΔpos.le (fun j => hN j k)
    have h1 : lam x k = dr⁻¹ * ⟪w, x⟫ := by
      simp only [lam, Pi.smul_apply, smul_eq_mul, hin, w, vecMul, dotProduct]
      congr 1; apply Finset.sum_congr rfl; intro j _; ring
    rw [h1, abs_mul]
    have h2 : |dr⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ hdr1
    calc |dr⁻¹| * |⟪w, x⟫| ≤ 1 * (‖w‖ * ‖x‖) :=
          mul_le_mul h2 (abs_real_inner_le_norm w x) (abs_nonneg _) zero_le_one
      _ ≤ Real.sqrt n * Δ * ‖x‖ := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  set g : EuclideanSpace ℝ (Fin n) := ∑ k, a (r k) with hg
  have hgcoord : WithLp.ofLp g = (fun _ => (1 : ℝ)) ᵥ* Mr := by
    funext j
    simp only [hg, WithLp.ofLp_sum, hrow, vecMul, dotProduct, one_mul]
    exact Finset.sum_apply _ _ _
  have hlamg : ∀ k, lam g k = 1 := by
    intro k
    have : lam g = (fun _ => (1 : ℝ)) := by
      simp only [lam, hgcoord, vecMul_vecMul, hNr, mul_adjugate, vecMul_smul, vecMul_one]
      rw [smul_smul, inv_mul_cancel₀ hdr0, one_smul]
    rw [this]
  have hgle : ‖g‖ ≤ n * (Real.sqrt n * Δ) := by
    calc ‖g‖ ≤ ∑ k, ‖a (r k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin n, Real.sqrt n * Δ := by
          apply Finset.sum_le_sum; intro k _
          apply norm_le_of_entries _ _ hΔpos.le
          intro j; simp [ha, SubdetDiameter.Polytope.rowVec]; exact hent _ _
      _ = n * (Real.sqrt n * Δ) := by simp
  have hg0 : g ≠ 0 := by
    intro h0
    have h1 := hlamg ⟨0, hn⟩
    have : lam g = 0 := by simp [lam, h0]
    rw [this] at h1; simp at h1
  have hgpos : 0 < ‖g‖ := norm_pos_iff.2 hg0
  refine ⟨‖g‖⁻¹ • g, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgpos.ne']
  intro c hc
  rw [Metric.mem_ball] at hc
  have hlamu : ∀ k, lam (‖g‖⁻¹ • g) k = ‖g‖⁻¹ := by
    intro k
    have : lam (‖g‖⁻¹ • g) = ‖g‖⁻¹ • lam g := by
      simp only [lam, WithLp.ofLp_smul, smul_vecMul, smul_comm (‖g‖⁻¹) dr⁻¹]
    rw [this, Pi.smul_apply, hlamg, smul_eq_mul, mul_one]
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hsnpos : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hpos : ∀ k, 0 ≤ lam c k := by
    intro k
    have h1 := hbound (c - ‖g‖⁻¹ • g) k
    rw [hsub, Pi.sub_apply, hlamu, ← dist_eq_norm] at h1
    have h2 : Real.sqrt n * Δ * dist c (‖g‖⁻¹ • g) ≤ ‖g‖⁻¹ := by
      have h3 : Real.sqrt n * Δ * dist c (‖g‖⁻¹ • g) ≤
          Real.sqrt n * Δ * (1 / ((n : ℝ) ^ 2 * (Δ : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hc.le (by positivity)
      refine h3.trans ?_
      rw [le_inv_comm₀ (by positivity) hgpos]
      refine hgle.trans (le_of_eq ?_)
      field_simp
      nlinarith [hsn]
    have := abs_le.1 h1
    linarith [this.1]
  intro y hy
  have hc' : WithLp.ofLp c = lam c ᵥ* Mr := (hI1 c).symm
  rw [hin, hc', ← dotProduct_mulVec]
  apply Finset.sum_nonpos
  intro k _
  have : (Mr *ᵥ WithLp.ofLp (y - v)) k = ⟪a (r k), y - v⟫ := by
    rw [hin, hrow]; rfl
  rw [this, inner_sub_right, htight k]
  exact mul_nonpos_of_nonneg_of_nonpos (hpos k) (by linarith [hy (r k)])
