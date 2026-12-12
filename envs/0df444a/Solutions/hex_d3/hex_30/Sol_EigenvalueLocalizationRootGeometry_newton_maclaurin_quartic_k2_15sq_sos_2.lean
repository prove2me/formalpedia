-- Prove2me | solution 2 for EigenvalueLocalizationRootGeometry.newton_maclaurin_quartic_k2_15sq_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:11:42.416996+00:00
-- url     : https://prove2.me/submissions/9fa4e053-653c-418d-9104-46beec850eef

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_2a.hex_46.Thm_EigenvalueLocalizationRootGeometry_sq_nonneg_int
import Theorems.hex_78.hex_df.Thm_EigenvalueLocalizationRootGeometry_tripleNewtonSOS_nonneg

open EigenvalueLocalizationRootGeometry

theorem solution (r₁ r₂ r₃ r₄ : Int) :
    let e₁ := r₁ + r₂ + r₃ + r₄;
    let e₂ := r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄;
    let e₃ := r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄;
    let e₄ := r₁ * r₂ * r₃ * r₄;
    8 * e₂ ^ 2 - 18 * e₁ * e₃
      = tripleNewtonSOS r₁ r₂ r₃ + tripleNewtonSOS r₁ r₂ r₄
        + tripleNewtonSOS r₁ r₃ r₄ + tripleNewtonSOS r₂ r₃ r₄
        + 4 * ((r₁ * r₂ - r₃ * r₄) ^ 2 + (r₁ * r₃ - r₂ * r₄) ^ 2 + (r₁ * r₄ - r₂ * r₃) ^ 2) ∧
    18 * e₁ * e₃ ≤ 8 * e₂ ^ 2 ∧
    3 * e₃ ^ 2 - 8 * e₂ * e₄
      = (r₃ * r₄ * (r₁ - r₂)) ^ 2 + (r₂ * r₄ * (r₁ - r₃)) ^ 2 + (r₂ * r₃ * (r₁ - r₄)) ^ 2
        + (r₁ * r₄ * (r₂ - r₃)) ^ 2 + (r₁ * r₃ * (r₂ - r₄)) ^ 2 + (r₁ * r₂ * (r₃ - r₄)) ^ 2 ∧
    8 * e₂ * e₄ ≤ 3 * e₃ ^ 2 := by
  dsimp only
  have hid1 : 8 * (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄) ^ 2
        - 18 * (r₁ + r₂ + r₃ + r₄) * (r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄)
      = tripleNewtonSOS r₁ r₂ r₃ + tripleNewtonSOS r₁ r₂ r₄
        + tripleNewtonSOS r₁ r₃ r₄ + tripleNewtonSOS r₂ r₃ r₄
        + 4 * ((r₁ * r₂ - r₃ * r₄) ^ 2 + (r₁ * r₃ - r₂ * r₄) ^ 2 + (r₁ * r₄ - r₂ * r₃) ^ 2) := by
    simp only [tripleNewtonSOS]; grind
  have ht1 := tripleNewtonSOS_nonneg r₁ r₂ r₃
  have ht2 := tripleNewtonSOS_nonneg r₁ r₂ r₄
  have ht3 := tripleNewtonSOS_nonneg r₁ r₃ r₄
  have ht4 := tripleNewtonSOS_nonneg r₂ r₃ r₄
  have hm1 := sq_nonneg_int (r₁ * r₂ - r₃ * r₄)
  have hm2 := sq_nonneg_int (r₁ * r₃ - r₂ * r₄)
  have hm3 := sq_nonneg_int (r₁ * r₄ - r₂ * r₃)
  have hid2 : 3 * (r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄) ^ 2
        - 8 * (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄) * (r₁ * r₂ * r₃ * r₄)
      = (r₃ * r₄ * (r₁ - r₂)) ^ 2 + (r₂ * r₄ * (r₁ - r₃)) ^ 2 + (r₂ * r₃ * (r₁ - r₄)) ^ 2
        + (r₁ * r₄ * (r₂ - r₃)) ^ 2 + (r₁ * r₃ * (r₂ - r₄)) ^ 2 + (r₁ * r₂ * (r₃ - r₄)) ^ 2 := by
    grind
  have hp1 := sq_nonneg_int (r₃ * r₄ * (r₁ - r₂))
  have hp2 := sq_nonneg_int (r₂ * r₄ * (r₁ - r₃))
  have hp3 := sq_nonneg_int (r₂ * r₃ * (r₁ - r₄))
  have hp4 := sq_nonneg_int (r₁ * r₄ * (r₂ - r₃))
  have hp5 := sq_nonneg_int (r₁ * r₃ * (r₂ - r₄))
  have hp6 := sq_nonneg_int (r₁ * r₂ * (r₃ - r₄))
  exact ⟨hid1, by omega, hid2, by omega⟩
