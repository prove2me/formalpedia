-- Prove2me | solution 1 for TransparencyTeamContracts.Submodular.Supplement.lemma_B_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:21:54.268888+00:00
-- url     : https://prove2.me/submissions/c748ef98-2890-4160-85d8-8a3bfd3564b1

import Definitions.hex_c9.hex_02.Def_TransparencyTeamContracts_Submodular_Supplement_SingleAgent

set_option autoImplicit false
set_option maxHeartbeats 2000000

open TransparencyTeamContracts.Submodular.Supplement

theorem solution (k X : ℝ) (hk : 0 ≤ k) (hX : 1 ≤ X) :
    AntitoneOn (fun c => R c k X) {c | RatioDomain k X c} := by
  intro c hc d hd hcd
  change RatioDomain k X c at hc
  change RatioDomain k X d at hd
  rcases hc with ⟨hc0, hck, hcx, hcD⟩
  rcases hd with ⟨hd0, hdk, hdx, hdD⟩
  let A : ℝ → ℝ := fun z => k + X * (1 - k * z)
  let B : ℝ → ℝ := fun z => k * (1 - z) + X * (X - 1) * (1 - k * z)
  let C : ℝ → ℝ := fun z => k + X ^ 2 * (1 - k * z)
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hXnn : 0 ≤ X := le_of_lt hX0
  have hXm : 0 ≤ X - 1 := sub_nonneg.mpr hX
  have hXsq : X ≤ X ^ 2 := by
    simpa only [mul_one, pow_two] using
      (mul_le_mul_of_nonneg_left hX hXnn)
  have hA (z : ℝ) (hz0 : 0 ≤ z) (hzX : z * X ^ 2 ≤ 1) : 0 < A z := by
    have hz1 : z * X ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hXsq hz0) hzX
    have hmul : 0 ≤ k * (1 - z * X) :=
      mul_nonneg hk (sub_nonneg.mpr hz1)
    have hrepr : A z = X + k * (1 - z * X) := by
      dsimp only [A]
      ring
    rw [hrepr]
    exact add_pos_of_pos_of_nonneg hX0 hmul
  have hB (z : ℝ) (hz0 : 0 < z)
      (hzD : 0 < fullDenominator z k X) : 0 < B z := by
    have hfactor : fullDenominator z k X = z * B z := by
      dsimp only [fullDenominator, B]
      ring
    rw [hfactor] at hzD
    exact pos_of_mul_pos_right hzD (le_of_lt hz0)
  have hAc : 0 < A c := hA c (le_of_lt hc0) hcx
  have hAd : 0 < A d := hA d (le_of_lt hd0) hdx
  have hBc : 0 < B c := hB c hc0 hcD
  have hBd : 0 < B d := hB d hd0 hdD
  have hreduce (z : ℝ) (hz0 : 0 < z) (hAz : 0 < A z) (hBz : 0 < B z) :
      R z k X = C z * (A z - 1) / (A z * B z) := by
    have hden : fullDenominator z k X = z * B z := by
      dsimp only [fullDenominator, B]
      ring
    have hdiff : mean1 z k X - mean0 z k X = z * A z := by
      dsimp only [mean1, mean0, A]
      ring
    have hmean : mean1 z k X = z * C z := by
      dsimp only [mean1, C]
      ring
    rw [R, hdiff, hmean, hden]
    field_simp [ne_of_gt hz0, ne_of_gt hAz, ne_of_gt hBz] <;> ring
  let P : ℝ :=
    X ^ 2 * (X * (X - 1) + k) * (1 - k * c) * (1 - k * d) +
      X * k * (k - 1) * ((1 - k * c) + (1 - k * d)) +
      k * (k - X) * (k - 1)
  have hidentity : R c k X - R d k X =
      k * (X - 1) * (d - c) * P / (A c * A d * B c * B d) := by
    rw [hreduce c hc0 hAc hBc, hreduce d hd0 hAd hBd]
    field_simp [ne_of_gt hAc, ne_of_gt hAd, ne_of_gt hBc, ne_of_gt hBd]
    dsimp only [A, B, C, P]
    ring
  have htc : 0 ≤ 1 - k * c := sub_nonneg.mpr hck
  have htd : 0 ≤ 1 - k * d := sub_nonneg.mpr hdk
  have hcore : 0 ≤ X * (X - 1) + k :=
    add_nonneg (mul_nonneg hXnn hXm) hk
  have hP : 0 ≤ P := by
    rcases le_total X k with hlarge | hsmall
    · have hkm : 0 ≤ k - 1 := sub_nonneg.mpr (le_trans hX hlarge)
      have hkXm : 0 ≤ k - X := sub_nonneg.mpr hlarge
      dsimp only [P]
      exact add_nonneg
        (add_nonneg
          (mul_nonneg
            (mul_nonneg (mul_nonneg (sq_nonneg X) hcore) htc) htd)
          (mul_nonneg
            (mul_nonneg (mul_nonneg hXnn hk) hkm) (add_nonneg htc htd)))
        (mul_nonneg (mul_nonneg hk hkXm) hkm)
    · have hXsqk : 0 ≤ X ^ 2 - k := sub_nonneg.mpr (le_trans hsmall hXsq)
      have hu : 0 ≤ 1 - c * X ^ 2 := sub_nonneg.mpr hcx
      have hv : 0 ≤ 1 - d * X ^ 2 := sub_nonneg.mpr hdx
      have hcert : X ^ 2 * P =
          (X - 1) * (X ^ 3 * (X ^ 2 - k) + (X - 1) * k ^ 2 * (X + k)) +
            k * (X - 1) * (X ^ 3 + k ^ 2) *
              ((1 - c * X ^ 2) + (1 - d * X ^ 2)) +
            k ^ 2 * (X * (X - 1) + k) * (1 - c * X ^ 2) *
              (1 - d * X ^ 2) := by
        dsimp only [P]
        ring
      have ht1 : 0 ≤
          (X - 1) * (X ^ 3 * (X ^ 2 - k) + (X - 1) * k ^ 2 * (X + k)) :=
        mul_nonneg hXm
          (add_nonneg
            (mul_nonneg (pow_nonneg hXnn 3) hXsqk)
            (mul_nonneg (mul_nonneg hXm (sq_nonneg k)) (add_nonneg hXnn hk)))
      have ht2 : 0 ≤ k * (X - 1) * (X ^ 3 + k ^ 2) *
          ((1 - c * X ^ 2) + (1 - d * X ^ 2)) :=
        mul_nonneg
          (mul_nonneg (mul_nonneg hk hXm)
            (add_nonneg (pow_nonneg hXnn 3) (sq_nonneg k)))
          (add_nonneg hu hv)
      have ht3 : 0 ≤ k ^ 2 * (X * (X - 1) + k) * (1 - c * X ^ 2) *
          (1 - d * X ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg k) hcore) hu) hv
      have hpoly : 0 ≤ X ^ 2 * P := by
        rw [hcert]
        exact add_nonneg (add_nonneg ht1 ht2) ht3
      exact nonneg_of_mul_nonneg_right hpoly (pow_pos hX0 2)
  have hdenpos : 0 < A c * A d * B c * B d :=
    mul_pos (mul_pos (mul_pos hAc hAd) hBc) hBd
  have hnum : 0 ≤ k * (X - 1) * (d - c) * P :=
    mul_nonneg (mul_nonneg (mul_nonneg hk hXm) (sub_nonneg.mpr hcd)) hP
  have hdiff : 0 ≤ R c k X - R d k X := by
    rw [hidentity]
    exact div_nonneg hnum (le_of_lt hdenpos)
  exact sub_nonneg.mp hdiff
