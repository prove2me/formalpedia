-- Prove2me | solution 1 for OpenProblems.QEDM082.claim
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T10:49:32.372483+00:00
-- url     : https://prove2.me/submissions/b683d784-0e63-4be2-8829-3ca801e572dc

import Definitions.hex_4e.hex_16.Def_QED_M082
import Theorems.hex_3a.hex_80.Thm_OAI_NumberTheory_ABC_Effective_explicit_abc_bound

namespace QEDM082FromABC

open OpenProblems.QEDM082

lemma rad_eq (n : ℕ) : OpenProblems.QEDM082.rad n = OAI.NumberTheory.ABC.radical n := rfl

lemma two_le_rad {n : ℕ} (hn : 2 ≤ n) : 2 ≤ OpenProblems.QEDM082.rad n := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
  have hle : p ≤ ∏ q ∈ n.primeFactors, q :=
    Finset.single_le_prod' (f := fun q => q)
      (fun q hq => (Nat.prime_of_mem_primeFactors hq).one_lt.le) hmem
  exact le_trans hp.two_le hle

lemma one_le_gpf (n : ℕ) : 1 ≤ gpf n := le_max_left _ _

theorem boundQ_quarter : BoundQ (4 : ℝ)⁻¹ := by
  set C : ℝ := (OAI.NumberTheory.ABC.Effective.cutoff 1 : ℝ) with hC
  have hCpos : 0 < C := by
    have : 0 < OAI.NumberTheory.ABC.Effective.cutoff 1 := by
      unfold OAI.NumberTheory.ABC.Effective.cutoff; positivity
    rw [hC]; exact_mod_cast this
  set C' : ℝ := |Real.log C|
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- choose κ with κ^4 / 24 ≥ 2 + C' / log 2
  set A : ℝ := 24 * (2 + C' / Real.log 2) + 1
  have hA : 1 ≤ A := by
    have : 0 ≤ C' / Real.log 2 := div_nonneg (abs_nonneg _) hlog2.le
    simp only [A]; nlinarith
  refine ⟨A, by linarith, ?_⟩
  intro a b c habc
  obtain ⟨ha, hb, hadd, hcop⟩ := habc
  have hc2 : 2 ≤ c := by omega
  have habc2 : 2 ≤ a * b * c := by
    have : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  set R : ℝ := (rad (a * b * c) : ℝ)
  have hR2 : (2 : ℝ) ≤ R := by simp only [R]; exact_mod_cast two_le_rad habc2
  set L : ℝ := Real.log R
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hR2
  have hL0 : 0 < L := lt_of_lt_of_le hlog2 hL
  -- abc at δ = 1
  have hbound := OAI.NumberTheory.ABC.Effective.explicit_abc_bound 1 one_pos a b c ha hb hadd hcop
  rw [← rad_eq] at hbound
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hRpos : 0 < R := by linarith
  have hlogc : Real.log c ≤ Real.log C + 2 * L := by
    have h1 : Real.log c ≤ Real.log (C * R ^ ((1 : ℝ) + 1)) :=
      Real.log_le_log hcpos hbound
    rw [Real.log_mul hCpos.ne' (Real.rpow_pos_of_pos hRpos _).ne',
      Real.log_rpow hRpos] at h1
    norm_num at h1; linarith
  -- exp (A * L^(1/4)) ≥ (A * L^(1/4))^4 / 24 = A^4 * L / 24 ≥ A * L / 24
  set y : ℝ := A * L ^ (4 : ℝ)⁻¹
  have hy0 : 0 ≤ y := mul_nonneg (by linarith) (Real.rpow_nonneg hL0.le _)
  have hpow : (L ^ (4 : ℝ)⁻¹) ^ (4 : ℕ) = L := by
    have := Real.rpow_inv_natCast_pow (x := L) (n := 4) hL0.le (by norm_num)
    simpa using this
  have hexp : y ^ 4 / 24 ≤ Real.exp y := by
    have := Real.pow_div_factorial_le_exp y hy0 4
    simpa [Nat.factorial] using this
  have hy4 : y ^ 4 = A ^ 4 * L := by
    simp only [y]; rw [mul_pow, hpow]
  have hA4 : A ≤ A ^ 4 := by
    have : 1 ≤ A ^ 3 := one_le_pow₀ hA
    nlinarith
  have key : Real.log C + 2 * L ≤ A * L / 24 := by
    have h1 : Real.log C ≤ C' := le_abs_self _
    have h2 : C' ≤ C' / Real.log 2 * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hL (abs_nonneg _)
    simp only [A]; nlinarith
  have hq : (1 : ℝ) ≤ ((min (gpf a) (min (gpf b) (gpf c)) : ℕ) : ℝ) := by
    exact_mod_cast le_min (one_le_gpf a) (le_min (one_le_gpf b) (one_le_gpf c))
  have hexp_pos : 0 ≤ Real.exp y := (Real.exp_pos _).le
  calc Real.log c ≤ Real.log C + 2 * L := hlogc
    _ ≤ A * L / 24 := key
    _ ≤ A ^ 4 * L / 24 := by gcongr
    _ = y ^ 4 / 24 := by rw [hy4]
    _ ≤ Real.exp y := hexp
    _ = 1 * Real.exp y := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hq hexp_pos

theorem claim_dev : Claim :=
  ⟨(4 : ℝ)⁻¹, by norm_num, by norm_num, Or.inr boundQ_quarter⟩

end QEDM082FromABC

theorem solution : OpenProblems.QEDM082.Claim := QEDM082FromABC.claim_dev
