-- Prove2me | solution 1 for ShadowIncapacity.proposition_S16
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T07:03:27.10469+00:00
-- url     : https://prove2.me/submissions/a989da5f-98bb-4d49-96c6-067a7e1dd0e9

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Definitions.hex_62.hex_72.Def_ShadowIncapacity_Qutrit

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

namespace ShadowIncapacity

private def gram {k : ℕ} (v w : Fin k → ℂ) : ℂ :=
  ∑ t, v t * star (w t)

private theorem gram_zero {k : ℕ} {v : Fin k → ℂ} (h : gram v v = 0) : v = 0 := by
  have hr : ∑ t, Complex.normSq (v t) = 0 := by
    have he := congrArg Complex.re h
    simpa [gram, Complex.mul_conj, Complex.re_sum] using he
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => Complex.normSq_nonneg (v t))).mp hr
  funext t
  exact Complex.normSq_eq_zero.mp (hz t (Finset.mem_univ t))

private theorem gram_add {k : ℕ} (v w : Fin k → ℂ) :
    gram (v + w) (v + w) = gram v v + gram v w + (gram w v + gram w w) := by
  simp only [gram, Pi.add_apply, star_add, add_mul, mul_add, Finset.sum_add_distrib]
  ring

private theorem gram_sub {k : ℕ} (v w : Fin k → ℂ) :
    gram (v - w) (v - w) = gram v v - gram v w - (gram w v - gram w w) := by
  simp only [gram, Pi.sub_apply, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

private def col {k : ℕ} (V : Matrix (Fin 3 × Fin k) (Fin 3) ℂ) (a i : Fin 3) :
    Fin k → ℂ := fun t => V (a, t) i

private def unitEntry (i j : Fin 3) : Op (Fin 3) := Matrix.single i j 1

private theorem mul_unit {k : ℕ} (V : Matrix (Fin 3 × Fin k) (Fin 3) ℂ)
    (i j a b : Fin 3) (t s : Fin k) :
    (V * unitEntry i j * Vᴴ) (a, t) (b, s) = V (a, t) i * star (V (b, s) j) := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · simp [unitEntry, Matrix.mul_single_apply_same, Matrix.conjTranspose_apply]
  · intro b' _ hb'
    simp [unitEntry, Matrix.mul_single_apply_of_ne (1 : ℂ) i j (a, t) b' hb' V]
  · simp

private theorem gram_eq {k : ℕ} {V : Matrix (Fin 3 × Fin k) (Fin 3) ℂ}
    (hV : ∀ X, stinespringMap V X = Λ X) (i j a b : Fin 3) :
    gram (col V a i) (col V b j) = Λ (unitEntry i j) a b := by
  rw [← hV]
  simp only [stinespringMap, WildeQIT.partialTraceRight, Matrix.of_apply, mul_unit, gram, col]

private theorem lam_entry (i j a b : Fin 3) :
    Λ (unitEntry i j) a b =
      (1 / 2 : ℂ) * (if a = i ∧ b = j then 1 else 0) +
        (1 / 4 : ℂ) * ((if i = j then 1 else 0) *
          (if a = b then 1 else 0) - (if b = i ∧ a = j then 1 else 0)) := by
  by_cases h : i = j
  · subst j
    simp [Λ, unitEntry, Matrix.single_apply, Matrix.one_apply, Matrix.trace_single_eq_same,
      eq_comm, and_comm]
  · simp [Λ, unitEntry, Matrix.single_apply, Matrix.trace_single_eq_of_ne i j (1 : ℂ) h,
      h, eq_comm, and_comm]

private theorem col_diag {k : ℕ} {V : Matrix (Fin 3 × Fin k) (Fin 3) ℂ}
    (hV : ∀ X, stinespringMap V X = Λ X) (i : Fin 3) : col V i i = col V 0 0 := by
  apply sub_eq_zero.mp
  apply gram_zero
  rw [gram_sub, gram_eq hV, gram_eq hV, gram_eq hV, gram_eq hV]
  simp only [lam_entry]
  by_cases h : i = 0
  · simp [h]
  · simp [h, Ne.symm h]

private theorem col_flip {k : ℕ} {V : Matrix (Fin 3 × Fin k) (Fin 3) ℂ}
    (hV : ∀ X, stinespringMap V X = Λ X) {i j : Fin 3} (h : i ≠ j) :
    col V i j = -col V j i := by
  apply eq_neg_iff_add_eq_zero.mpr
  apply gram_zero
  rw [gram_add, gram_eq hV, gram_eq hV, gram_eq hV, gram_eq hV]
  simp [lam_entry, h, Ne.symm h]

private def outer {k : ℕ} (v : Fin k → ℂ) : Op (Fin k) := vecMulVec v (star v)

private theorem outer_psd {k : ℕ} (v : Fin k → ℂ) : (outer v).PosSemidef := by
  simpa [outer] using Matrix.posSemidef_vecMulVec_self_star v

private theorem outer_neg {k : ℕ} (v : Fin k → ℂ) : outer (-v) = outer v := by
  ext a b
  simp [outer, vecMulVec]

private theorem comp_eq {k : ℕ} (V : Matrix (Fin 3 × Fin k) (Fin 3) ℂ) (i : Fin 3) :
    stinespringComp V (unitEntry i i) = ∑ a, outer (col V a i) := by
  ext a b
  simp [stinespringComp, WildeQIT.partialTraceLeft, mul_unit, Matrix.sum_apply, outer, vecMulVec, col]

private theorem positive_of_cp {k : ℕ} {D : SOp (Fin k) (Fin 3)}
    (hD : IsCP D) {S : Op (Fin k)} (hS : S.PosSemidef) : (D S).PosSemidef := by
  have h := (hD 1 _ (hS.submatrix (Prod.snd : Fin 1 × Fin k → Fin k))).submatrix
    (fun b : Fin 3 => ((0 : Fin 1), b))
  exact h

theorem _root_.solution : ¬ IsAntidegradable Λ := by
  rintro ⟨k, V, _, hV, D, hD, hDV⟩
  let W (a i : Fin 3) := D (outer (col V a i))
  have hs (a : Fin 3) : W a a = W 0 0 := by
    dsimp [W]
    rw [col_diag hV a]
  have hf {a i : Fin 3} (h : a ≠ i) : W a i = W i a := by
    dsimp [W]
    rw [col_flip hV h, outer_neg]
  have hnn (a i b : Fin 3) : 0 ≤ (W a i b b).re :=
    (Complex.nonneg_iff.mp ((positive_of_cp hD.2.1 (outer_psd (col V a i))).diag_nonneg (i := b))).1
  have he (i b : Fin 3) :
      (W 0 i b b).re + ((W 1 i b b).re + (W 2 i b b).re) =
        if b = i then 1 / 2 else 1 / 4 := by
    have h := hDV (unitEntry i i)
    rw [comp_eq, Fin.sum_univ_three, hD.1.1, hD.1.1] at h
    have hh := congrArg (fun S : Op (Fin 3) => (S b b).re) h
    change ((W 0 i b b + W 1 i b b + W 2 i b b).re) =
      (Λ (unitEntry i i) b b).re at hh
    rw [lam_entry] at hh
    by_cases hbi : b = i <;> simpa [hbi, Complex.add_re, add_assoc] using hh
  have h01 : W 1 0 = W 0 1 := hf (by decide)
  have h02 : W 2 0 = W 0 2 := hf (by decide)
  have h12 : W 2 1 = W 1 2 := hf (by decide)
  have hz (b : Fin 3) : (W 0 0 b b).re = 0 := by
    have e0 := he 0 b
    have e1 := he 1 b
    have e2 := he 2 b
    rw [h01, h02] at e0
    rw [hs 1, h12] at e1
    rw [hs 2] at e2
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> decide
    rcases hb with rfl | rfl | rfl <;>
      norm_num [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at e0 e1 e2
    · linarith [hnn 0 0 0, hnn 1 2 0]
    · linarith [hnn 0 0 1, hnn 0 2 1]
    · linarith [hnn 0 0 2, hnn 0 1 2]
  have ht : (W 0 0).trace.re = 0 := by
    simp [Matrix.trace, Matrix.diag, Complex.re_sum, hz]
  have ht' : (W 0 0).trace = 1 / 2 := by
    change (D (outer (col V 0 0))).trace = _
    rw [hD.2.2]
    change gram (col V 0 0) (col V 0 0) = _
    rw [gram_eq hV, lam_entry]
    norm_num
  rw [ht'] at ht
  norm_num at ht

end ShadowIncapacity
