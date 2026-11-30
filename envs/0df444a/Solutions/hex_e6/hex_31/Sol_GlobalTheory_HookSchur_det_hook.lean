-- Prove2me | solution 1 for GlobalTheory.HookSchur.det_hook
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:42:50.001092+00:00
-- url     : https://prove2.me/submissions/dfe6610a-9e92-455d-a218-bc94c72025be

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookDeterminantRatio
import Theorems.hex_ab.hex_da.Thm_GlobalTheory_HookSchur_rem_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.HookSchur
variable {R : Type} [CommRing R] (x : ℕ → R)
namespace GlobalTheory.HookSchur
theorem _root_.solution (N k r : ℕ) (hr : r < k) (hk : k ≤ N) :
    Matrix.det (Matrix.of fun i c : Fin N => x i ^ hookRho N k r c) =
      hs x N (k - r) r * Matrix.det (Matrix.of fun i c : Fin N => x i ^ rho N c) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set V : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i c => x i ^ rho (n + 1) c with hV
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i c => x i ^ hookRho (n + 1) k r c with hM
  let j : Fin (n + 1) := ⟨r, by omega⟩
  have h1 := Matrix.det_updateCol_sum V j (fun c => (-1) ^ (c : ℕ) * hs x (n + 1) (k - r) c)
  have h2 : V.updateCol j (fun i => ∑ c : Fin (n + 1),
      ((-1) ^ (c : ℕ) * hs x (n + 1) (k - r) c) • V i c) = M.submatrix id j.cycleRange := by
    ext i c
    rw [Matrix.submatrix_apply, Matrix.updateCol_apply]
    rcases lt_trichotomy c j with h | h | h
    · rw [if_neg h.ne]
      have hc : ((j.cycleRange c : Fin (n + 1)) : ℕ) = c + 1 := Fin.coe_cycleRange_of_lt h
      have h' : (c : ℕ) < r := h
      simp only [hV, hM, Matrix.of_apply, id, hookRho, rho, hc]
      rw [if_neg (by omega), if_pos (by omega)]
      congr 1; omega
    · subst h
      rw [if_pos rfl, Fin.cycleRange_self]
      have := rem_eq x (n + 1) (k - r) i i.2
      rw [rem, ← Fin.sum_univ_eq_sum_range
        (fun c => (-1) ^ c * hs x (n + 1) (k - r) c * x i ^ (n + 1 - 1 - c))] at this
      simp only [hV, hM, Matrix.of_apply, id, hookRho, rho, smul_eq_mul]
      rw [this]; simp
    · rw [if_neg h.ne', Fin.cycleRange_of_gt h]
      have h' : r < (c : ℕ) := h
      simp only [hV, hM, Matrix.of_apply, id, hookRho, rho]
      rw [if_neg (by omega), if_neg (by omega), add_zero]
  rw [h2, Matrix.det_permute', Fin.sign_cycleRange, smul_eq_mul] at h1
  have h3 : ((-1 : R) ^ r) * M.det = (-1) ^ r * (hs x (n + 1) (k - r) r * V.det) := by
    rw [← mul_assoc]
    simpa [j] using h1
  have hu : IsUnit ((-1 : R) ^ r) := (isUnit_one.neg).pow r
  exact hu.mul_left_cancel h3
end GlobalTheory.HookSchur
