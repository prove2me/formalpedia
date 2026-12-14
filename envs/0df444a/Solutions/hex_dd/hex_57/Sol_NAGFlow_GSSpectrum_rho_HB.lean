-- Prove2me | solution 1 for NAGFlow.GSSpectrum.rho_HB
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:30.408112+00:00
-- url     : https://prove2.me/submissions/6c7c7964-afb7-4eba-9b85-496a0c832d07

import Mathlib
import Definitions.hex_ad.hex_f2.Def_NAGFlow_GSSpectrum_Setting

open Matrix NAGFlow.GSSpectrum

private lemma hb_quadratic_norm {b m : ℝ} {z : ℂ} (hb : 0 < b) (hm : m ^ 2 ≤ 4 * b)
    (hz : (b : ℂ) * z ^ 2 - (m : ℂ) * z + 1 = 0) :
    ‖z‖ = 1 / Real.sqrt b := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hre him
  have hprod : (2 * b * z.re - m) * z.im = 0 := by
    linear_combination him
  have hx : 2 * b * z.re - m = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact h
    · rw [h] at hre
      have hs : (2 * b * z.re - m) ^ 2 = m ^ 2 - 4 * b := by
        linear_combination 4 * b * hre
      exact sq_eq_zero_iff.mp (le_antisymm (hs.trans_le (sub_nonpos.mpr hm)) (sq_nonneg _))
  have hs : ‖z‖ ^ 2 = 1 / b := by
    rw [Complex.sq_norm, Complex.normSq_apply, eq_div_iff hb.ne']
    linear_combination z.re * hx - hre
  rw [← Real.sqrt_sq (norm_nonneg z), hs, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),
    Real.sqrt_one]

private lemma hb_root_norm {α t : ℝ} {z : ℂ} (hα : 0 < α) (ht : 1 ≤ t)
    (hstep : α ^ 2 * t ≤ 4)
    (hz : (z - 1) * (z * (1 + 2 * (α : ℂ)) - 1) + (α : ℂ) ^ 2 * z * t = 0) :
    ‖z‖ = 1 / Real.sqrt (1 + 2 * α) := by
  have hα4 : α ≤ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg α)]
  have ht0 : 0 ≤ t := by linarith
  have hd : (2 + 2 * α - α ^ 2 * t) ^ 2 ≤ 4 * (1 + 2 * α) := by
    have h := mul_nonneg (sq_nonneg α)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hstep))
        (mul_nonneg (mul_nonneg hα.le ht0) (sub_nonneg.mpr hα4)))
    linarith only [h]
  apply hb_quadratic_norm (by positivity) hd
  push_cast
  linear_combination hz

private lemma hb_pencil {n : Type} [Fintype n] [DecidableEq n]
    {D C : Matrix n n ℝ} {z : ℂ} (hD : IsUnit D.det) (hz : z ∈ cspec (D⁻¹ * C)) :
    (z • D.map (algebraMap ℝ ℂ) - C.map (algebraMap ℝ ℂ)).det = 0 := by
  rw [cspec, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not] at hz
  have h : D * (D⁻¹ * C) = C := by rw [← mul_assoc, mul_nonsing_inv D hD, one_mul]
  have hz' := congrArg (fun c => (D.map (algebraMap ℝ ℂ)).det * c) hz
  rwa [← det_mul, mul_sub, Matrix.mul_smul, mul_one, ← Matrix.map_mul, h, mul_zero] at hz'

private lemma hb_radius {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} {r : ℝ} (h : ∀ z ∈ cspec M, ‖z‖ = r) : IsSpecRadius M r := by
  obtain ⟨z, hz⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ
    (M.map (algebraMap ℝ ℂ))
  refine ⟨⟨z, hz, h z hz⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (h w hw).le

private lemma hb_mode {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {a b : ℂ}
    (h : (a • (1 : Matrix (Fin d) (Fin d) ℂ) + b • A.map (algebraMap ℝ ℂ)).det = 0) :
    ∃ lam ∈ spectrum ℝ A, a + b * (lam : ℂ) = 0 := by
  let U : Matrix (Fin d) (Fin d) ℝ := hA.eigenvectorUnitary
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hdiag : star U * A * U = diagonal hA.eigenvalues := by
    simpa only [Unitary.conjStarAlgAut_star_apply, RCLike.ofReal_real_eq_id, Function.id_comp, U]
      using hA.conjStarAlgAut_star_eigenvectorUnitary
  let f := algebraMap ℝ ℂ
  have hp : ((star U).map f * (a • 1 + b • A.map f) * U.map f).det = 0 := by
    rw [det_mul, det_mul, h, mul_zero, zero_mul]
  rw [mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, mul_one,
    Matrix.smul_mul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
    hU, hdiag, Matrix.map_one f (map_zero f) (map_one f), diagonal_map (map_zero f),
    smul_one_eq_diagonal, ← diagonal_smul, diagonal_add, det_diagonal] at hp
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp
  exact ⟨_, hA.eigenvalues_mem_spectrum_real i, hi⟩

private lemma hb_block {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    {x y w c : ℂ} (hy : y ≠ 0)
    (h : (fromBlocks (x • 1) ((-y) • 1) (w • A) (c • 1)).det = 0) :
    ((x * c) • (1 : Matrix n n ℂ) + (y * w) • A).det = 0 := by
  let I : Matrix n n ℂ := 1
  have htop : x • I * (y • I) + (-y) • I * (x • I) = 0 := by
    simp only [I, Matrix.mul_smul, mul_one, smul_smul, ← add_smul]
    rw [show y * x + x * -y = 0 by ring, zero_smul]
  have hp : (fromBlocks (x • I) ((-y) • I) (w • A) (c • I) *
      fromBlocks 0 (y • I) I (x • I)).det = 0 := by rw [det_mul, h, zero_mul]
  rw [fromBlocks_multiply, htop, mul_zero, zero_add, det_fromBlocks_zero₁₂] at hp
  unfold I at hp
  rw [mul_one, det_smul, det_one, mul_one] at hp
  have hq := (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr hy))
  rwa [Matrix.mul_smul, Matrix.mul_smul, mul_one, mul_one, smul_smul, smul_smul, add_comm] at hq

private lemma hb_global_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {α μ : ℝ} {z : ℂ} (hA : A.IsHermitian) (hα : 0 < α)
    (hz : z ∈ cspec (EG α (GHB A μ))) :
    ∃ lam ∈ spectrum ℝ A,
      (z - 1) * (z * (1 + 2 * (α : ℂ)) - 1) + (α : ℂ) ^ 2 * z * (↑(lam / μ) : ℂ) = 0 := by
  let I : Matrix (Fin d) (Fin d) ℝ := 1
  let D := fromBlocks I 0 ((α / μ) • A) ((1 + 2 * α) • I)
  let C := fromBlocks I (α • I) 0 I
  have hD : 1 - α • blockLower (GHB A μ) = D := by
    ext (i | i) (j | j) <;>
      simp [blockLower, GHB, D, I, Matrix.one_apply, div_eq_mul_inv, mul_assoc]
    split_ifs <;> ring
  have hC : 1 + α • (GHB A μ - blockLower (GHB A μ)) = C := by
    ext (i | i) (j | j) <;> simp [blockLower, GHB, C, I, Matrix.one_apply]
  rw [EG, gsE, hD, hC] at hz
  have hu : IsUnit D.det := by
    rw [isUnit_iff_ne_zero]
    simp only [D, I, det_fromBlocks_zero₁₂, det_smul, det_one, one_mul, mul_one]
    positivity
  have hp := hb_pencil hu hz
  have hmat : z • D.map (algebraMap ℝ ℂ) - C.map (algebraMap ℝ ℂ) =
      fromBlocks ((z - 1) • 1) ((-(α : ℂ)) • 1)
        ((z * ((α : ℂ) / μ)) • A.map (algebraMap ℝ ℂ)) ((z * (1 + 2 * (α : ℂ)) - 1) • 1) := by
    ext (i | i) (j | j) <;> simp [D, C, I, Matrix.one_apply, Complex.coe_algebraMap, mul_assoc] <;>
      split_ifs <;> simp
  rw [hmat] at hp
  obtain ⟨lam, hl, he⟩ := hb_mode hA (hb_block (by exact_mod_cast hα.ne') hp)
  refine ⟨lam, hl, ?_⟩
  push_cast
  simp only [div_eq_mul_inv] at he ⊢
  linear_combination he

private lemma hb_scalar_eq {α lam μ : ℝ} {z : ℂ} (hα : 0 < α)
    (hz : z ∈ cspec (ER α (RHB lam μ))) :
    (z - 1) * (z * (1 + 2 * (α : ℂ)) - 1) + (α : ℂ) ^ 2 * z * (↑(lam / μ) : ℂ) = 0 := by
  have hu : IsUnit (1 - α • lowerTri2 (RHB lam μ)).det := by
    rw [isUnit_iff_ne_zero]
    norm_num [det_fin_two, lowerTri2, RHB, Matrix.one_apply]
    linarith
  rw [ER, gsE] at hz
  have hp := hb_pencil hu hz
  norm_num [det_fin_two, lowerTri2, RHB, Matrix.one_apply, Complex.coe_algebraMap] at hp
  push_cast
  linear_combination hp

theorem solution {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (μ L α : ℝ) (hA : IsQuadModel A μ L)
    (hμ : 0 < μ) (hα : 0 < α) (h127 : α ≤ 2 / Real.sqrt (kappa μ L)) :
    (∀ lam ∈ spectrum ℝ A, |(RHB lam μ).trace| ≤ 2 * Real.sqrt (RHB lam μ).det) ∧
      (∀ lam ∈ spectrum ℝ A, IsSpecRadius (ER α (RHB lam μ)) (1 / Real.sqrt (1 + 2 * α))) ∧
      IsSpecRadius (EG α (GHB A μ)) (1 / Real.sqrt (1 + 2 * α)) ∧
      ∀ z ∈ cspec (EG α (GHB A μ)), ‖z‖ = 1 / Real.sqrt (1 + 2 * α) := by
  have hκ : 0 < L / μ := div_pos (hμ.trans_le (hA.bounds μ hA.mu_mem).2) hμ
  have hstep : α ^ 2 * (L / μ) ≤ 4 := by
    have hp : α * Real.sqrt (L / μ) ≤ 2 := (le_div_iff₀ (Real.sqrt_pos.mpr hκ)).mp h127
    have hs := (sq_le_sq₀ (by positivity) (by norm_num)).mpr hp
    rwa [mul_pow, Real.sq_sqrt hκ.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at hs
  have hlower (lam : ℝ) (hl : lam ∈ spectrum ℝ A) : 1 ≤ lam / μ := by
    exact (one_le_div hμ).mpr (hA.bounds lam hl).1
  have hupper (lam : ℝ) (hl : lam ∈ spectrum ℝ A) : α ^ 2 * (lam / μ) ≤ 4 :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hA.bounds lam hl).2 hμ.le)
      (sq_nonneg α)).trans hstep
  have hall (z : ℂ) (hz : z ∈ cspec (EG α (GHB A μ))) :
      ‖z‖ = 1 / Real.sqrt (1 + 2 * α) := by
    obtain ⟨lam, hl, he⟩ := hb_global_eq hA.symm hα hz
    exact hb_root_norm hα (hlower lam hl) (hupper lam hl) he
  have hm := hA.mu_mem
  rw [hA.symm.spectrum_real_eq_range_eigenvalues] at hm
  obtain ⟨i, _⟩ := hm
  let _ : Nonempty (Fin d) := ⟨i⟩
  refine ⟨?_, ?_, hb_radius hall, hall⟩
  · intro lam hl
    have ht := hlower lam hl
    have hs : 1 ≤ Real.sqrt (lam / μ) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      simpa using ht
    norm_num [trace_fin_two, det_fin_two, RHB]
    linarith
  · intro lam hl
    apply hb_radius
    intro z hz
    exact hb_root_norm hα (hlower lam hl) (hupper lam hl) (hb_scalar_eq hα hz)
