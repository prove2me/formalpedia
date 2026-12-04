-- Prove2me | solution 1 for HKOT23.lazy_moment_contraction
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-04T18:24:59.252666+00:00
-- url     : https://prove2.me/submissions/92cb75b1-315c-4c4c-9082-443f7a74101b

import Mathlib

set_option autoImplicit false
theorem solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T P : E →L[ℂ] E) (hTP : T * P = P) (hPT : P * T = P)
    (hPP : P * P = P) (hcomp : ‖1 - P‖ ≤ 1)
    (a γ : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hT : ‖T - P‖ ≤ 1 - γ) (L : ℕ) :
    ‖((1-a) • (1 : E →L[ℂ] E) + a • T)^(L+1) - P‖ ≤ (1-a*γ)^(L+1) := by
  let A : E →L[ℂ] E := (1-a) • (1 : E →L[ℂ] E) + a • T
  have hweights : (1-a) • P + a • P = P := by
    rw [← add_smul, sub_add_cancel, one_smul]
  have hAP : A * P = P := by
    rw [show A = (1-a) • (1 : E →L[ℂ] E) + a • T from rfl, add_mul,
      smul_mul_assoc, smul_mul_assoc, one_mul, hTP, hweights]
  have hPA : P * A = P := by
    rw [show A = (1-a) • (1 : E →L[ℂ] E) + a • T from rfl, mul_add,
      mul_smul_comm, mul_smul_comm, mul_one, hPT, hweights]
  have hfix (j : ℕ) : A^j * P = P := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_assoc, ih, hAP]
  have hpow (j : ℕ) : A^(j+1) - P = (A-P)^(j+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ A, pow_succ (A-P), ← ih, sub_mul, mul_sub, mul_sub, hfix, hPA, hPP]
      abel
  have hdev : A-P = (1-a) • ((1 : E →L[ℂ] E)-P) + a • (T-P) := by
    calc
      A-P = A-((1-a) • P + a • P) := congrArg (fun x => A-x) hweights.symm
      _ = _ := by dsimp [A]; rw [smul_sub, smul_sub]; abel
  have hbound : ‖A-P‖ ≤ 1-a*γ := by
    rw [hdev]
    calc
      _ ≤ ‖(1-a) • ((1 : E →L[ℂ] E)-P)‖ + ‖a • (T-P)‖ := norm_add_le _ _
      _ = (1-a) * ‖(1 : E →L[ℂ] E)-P‖ + a * ‖T-P‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha'),
          Real.norm_of_nonneg ha]
      _ ≤ (1-a)*1+a*(1-γ) := add_le_add
        (mul_le_mul_of_nonneg_left hcomp (sub_nonneg.mpr ha'))
        (mul_le_mul_of_nonneg_left hT ha)
      _ = _ := by ring
  change ‖A^(L+1) - P‖ ≤ _
  rw [hpow]
  have hnonneg : 0 ≤ 1-a*γ := (norm_nonneg _).trans hbound
  induction L with
  | zero => simpa using hbound
  | succ L ih =>
    rw [pow_succ (A-P), pow_succ (1-a*γ)]
    exact (norm_mul_le _ _).trans (mul_le_mul ih hbound (norm_nonneg _)
      (pow_nonneg hnonneg _))
