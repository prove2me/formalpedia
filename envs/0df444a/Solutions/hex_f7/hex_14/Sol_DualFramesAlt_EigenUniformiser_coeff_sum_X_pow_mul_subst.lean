-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.coeff_sum_X_pow_mul_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:16:32.971808+00:00
-- url     : https://prove2.me/submissions/bc861adb-6bf3-41f4-8d9e-16a47a2359a2

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O]
section Coordinate
variable {p : PowerSeries O} (hp0 : constantCoeff p = 0) (hp1 : IsUnit (coeff 1 p))
include hp0 hp1
end Coordinate
private theorem coeff_subst_X_pow_eq_ite_dvd {s : ℕ} (hs : s ≠ 0) (h : PowerSeries O) (k : ℕ) :
    coeff k (PowerSeries.subst (X ^ s : PowerSeries O) h) = if s ∣ k then coeff (k / s) h else 0 := by
  rw [coeff_subst' (R := O) (HasSubst.X_pow (R := O) hs)]
  by_cases hk : s ∣ k
  · obtain ⟨m, rfl⟩ := hk
    rw [finsum_eq_single _ m]
    · try beta_reduce
      rw [if_pos (dvd_mul_right s m), Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hs), ← pow_mul]
      simp [coeff_X_pow]
    · intro d hd
      try beta_reduce
      rw [← pow_mul, coeff_X_pow, if_neg, smul_zero]
      intro h'
      exact hd (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs) h').symm
  · rw [if_neg hk, finsum_eq_single _ 0]
    · try beta_reduce
      rw [pow_zero, coeff_one, if_neg, smul_zero]
      rintro rfl
      exact hk (dvd_zero s)
    · intro d _
      try beta_reduce
      rw [← pow_mul, coeff_X_pow, if_neg, smul_zero]
      rintro rfl
      exact hk (dvd_mul_right s d)
end DualFramesAlt.EigenUniformiser
end

set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O]
namespace DualFramesAlt.EigenUniformiser
theorem _root_.solution {s : ℕ} (hs : s ≠ 0) (a : Fin s → PowerSeries O)
    (j : Fin s) (m : ℕ) :
    coeff (s * m + j) (∑ i : Fin s, X ^ (i : ℕ) * PowerSeries.subst (X ^ s : PowerSeries O) (a i)) =
      coeff m (a j) := by
  rw [map_sum, Finset.sum_eq_single j]
  · try beta_reduce
    rw [coeff_X_pow_mul', if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel, coeff_subst_X_pow_eq_ite_dvd hs,
      if_pos (dvd_mul_right s m), Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hs)]
  · intro i _ hij
    try beta_reduce
    rw [coeff_X_pow_mul']
    by_cases hle : (i : ℕ) ≤ s * m + j
    · rw [if_pos hle, coeff_subst_X_pow_eq_ite_dvd hs, if_neg]
      rintro ⟨t, ht⟩
      apply hij
      have h1 : (j : ℕ) + s * m = i + s * t := by omega
      have h2 : ((j : ℕ) + s * m) % s = ((i : ℕ) + s * t) % s := by rw [h1]
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt,
        Nat.mod_eq_of_lt i.isLt] at h2
      exact Fin.ext h2.symm
    · rw [if_neg hle]
  · intro hj
    exact absurd (Finset.mem_univ j) hj
end DualFramesAlt.EigenUniformiser
