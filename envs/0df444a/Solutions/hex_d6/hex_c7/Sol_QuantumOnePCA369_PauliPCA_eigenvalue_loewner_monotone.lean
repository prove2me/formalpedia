-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.eigenvalue_loewner_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:51:07.479095+00:00
-- url     : https://prove2.me/submissions/36fa8fef-3c5b-4f3b-9dcc-c70338dd5da7

import Mathlib
import Theorems.hex_8c.hex_ac.Thm_QuantumOnePCA369_PauliPCA_hermitian_courant_fischer
open Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA.LOaux
open QuantumOnePCA369.PauliPCA
theorem loewner_mono {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : (B - A).PosSemidef)
    (i : Fin (Fintype.card n)) : hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by
  obtain ⟨-, ⟨W, hWdim, hW⟩⟩ := hermitian_courant_fischer A hA i
  obtain ⟨h1, -⟩ := hermitian_courant_fischer B hB i
  obtain ⟨x, hxW, hx0, hx⟩ := h1 W (by omega)
  have ha := hW x hxW
  have hpsd : 0 ≤ (star x ⬝ᵥ ((B - A) *ᵥ x)).re :=
    (Complex.nonneg_iff.1 (hAB.dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at hpsd
  have hpos : 0 < (star x ⬝ᵥ x).re := by
    obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
      by_contra h; push Not at h; exact hx0 (funext h)
    have : (star x ⬝ᵥ x).re = ∑ i, Complex.normSq (x i) := by
      simp [dotProduct, Complex.re_sum, Complex.normSq_apply, Complex.mul_re]
    rw [this]
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨l, Finset.mem_univ _, Complex.normSq_pos.2 hl⟩
  nlinarith
end QuantumOnePCA369.PauliPCA.LOaux
open Matrix ComplexOrder in
theorem solution :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian), (B - A).PosSemidef → ∀ (i : Fin (Fintype.card n)), hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by
  intro n _ _ A B hA hB hAB i
  exact QuantumOnePCA369.PauliPCA.LOaux.loewner_mono A B hA hB hAB i
