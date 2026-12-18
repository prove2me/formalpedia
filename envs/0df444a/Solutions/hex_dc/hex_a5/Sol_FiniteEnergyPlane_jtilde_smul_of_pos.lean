-- Prove2me | solution 1 for FiniteEnergyPlane.jtilde_smul_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T09:38:50.98249+00:00
-- url     : https://prove2.me/submissions/e2d58170-a088-4cda-9afd-199938190a5f

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting



namespace FiniteEnergyPlane

theorem endrH_scale_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : 0 < scaleToS H y ∧ H (scaleToS H y • y) = 1 := by
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
  unfold scaleToS
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem endrH_scale_unique {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) (t : ℝ) (ht : 0 < t) (hHt : H (t • y) = 1) : scaleToS H y = t := by
  obtain ⟨r, _, hu⟩ := hH.2.1 y hy
  have h1 := hu t ⟨ht, hHt⟩
  have h2 := hu (scaleToS H y) (endrH_scale_spec H hH y hy)
  rw [h1, h2]

theorem jtilde_smul_of_pos_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (y : V n) {c : ℝ} (hc : 0 < c) :
    Jtilde H J (c • y) = Jtilde H J y := by
  by_cases hy : y = 0
  · rw [hy, smul_zero]
  obtain ⟨hr, hHx⟩ := endrH_scale_spec H hH y hy
  have hcy : c • y ≠ 0 := smul_ne_zero hc.ne' hy
  have hsc : scaleToS H (c • y) = scaleToS H y / c := by
    apply endrH_scale_unique H hH _ hcy _ (div_pos hr hc)
    rw [smul_smul, div_mul_cancel₀ _ hc.ne']; exact hHx
  have hpr : proj H (c • y) = proj H y := by
    unfold proj; rw [hsc, smul_smul, div_mul_cancel₀ _ hc.ne']
  ext1 v
  have hform : ∀ z : V n, Jtilde H J z v =
      ((scaleToS H z / (2 * fderiv ℝ H (proj H z) (proj H z))) * fderiv ℝ H (proj H z) v) •
        ((scaleToS H z)⁻¹ • reeb H (proj H z)) -
      (scaleToS H z * liouvilleCLM (proj H z) v) • ((2:ℝ) • z) +
      J (proj H z) (v -
        ((scaleToS H z / (2 * fderiv ℝ H (proj H z) (proj H z))) * fderiv ℝ H (proj H z) v) •
          ((2:ℝ) • z) -
        (scaleToS H z * liouvilleCLM (proj H z) v) • ((scaleToS H z)⁻¹ • reeb H (proj H z))) :=
    fun z => rfl
  rw [hform, hform, hpr, hsc]
  set r := scaleToS H y
  set D := fderiv ℝ H (proj H y) (proj H y)
  set R := reeb H (proj H y)
  have k1 : ∀ a : ℝ, (r / c / (2 * D) * a) • ((r / c)⁻¹ • R) = (r / (2 * D) * a) • (r⁻¹ • R) := by
    intro a; rw [smul_smul, smul_smul]; congr 1; field_simp
  have k2 : ∀ a : ℝ, (r / c * a) • ((2:ℝ) • (c • y)) = (r * a) • ((2:ℝ) • y) := by
    intro a; simp only [smul_smul]; congr 1; field_simp
  have k3 : ∀ a : ℝ, (r / c / (2 * D) * a) • ((2:ℝ) • (c • y)) =
      (r / (2 * D) * a) • ((2:ℝ) • y) := by
    intro a; simp only [smul_smul]; congr 1; field_simp
  have k4 : ∀ a : ℝ, (r / c * a) • ((r / c)⁻¹ • R) = (r * a) • (r⁻¹ • R) := by
    intro a; rw [smul_smul, smul_smul]; congr 1; field_simp
  rw [k1, k2, k3, k4]

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (y : V n) {c : ℝ} (hc : 0 < c) :
    Jtilde H J (c • y) = Jtilde H J y :=
  jtilde_smul_of_pos_aux H hH J y hc
