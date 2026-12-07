-- Prove2me | solution 1 for RealQT.corollary_B_5
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T21:04:51.337063+00:00
-- url     : https://prove2.me/submissions/ce23abfc-b4af-4b25-aaf3-35ed572b3e14

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

noncomputable def rqW (a b : Fin 2) : ℂ := ⟨I2 a b, J2 a b⟩

noncomputable def rqC (n : ℕ) (x y : Fin n → Fin 2) : ℂ :=
  (((1 / 2 : ℝ) ^ (n - 1) : ℝ) : ℂ) * ∏ i, rqW (x i) (y i)

theorem rq_closed (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → Fin 2) :
    Ibar n x y = (rqC n x y).re ∧ Jbar n x y = (rqC n x y).im := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [rqC, rqW, Ibar, Jbar, IJbar]
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hI : Ibar (m + 2) x y = (1 / 2 : ℝ) *
        (Ibar (m + 1) (Fin.init x) (Fin.init y) * I2 (x (Fin.last _)) (y (Fin.last _)) -
         Jbar (m + 1) (Fin.init x) (Fin.init y) * J2 (x (Fin.last _)) (y (Fin.last _))) := rfl
    have hJ : Jbar (m + 2) x y = (1 / 2 : ℝ) *
        (Jbar (m + 1) (Fin.init x) (Fin.init y) * I2 (x (Fin.last _)) (y (Fin.last _)) +
         Ibar (m + 1) (Fin.init x) (Fin.init y) * J2 (x (Fin.last _)) (y (Fin.last _))) := rfl
    have hc : rqC (m + 2) x y = (((1 / 2 : ℝ)) : ℂ) * rqC (m + 1) (Fin.init x) (Fin.init y) *
        rqW (x (Fin.last _)) (y (Fin.last _)) := by
      unfold rqC
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.init, Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, pow_succ]
      push_cast; ring
    obtain ⟨i1, j1⟩ := ih (Fin.init x) (Fin.init y)
    rw [hI, hJ, hc, i1, j1]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, rqW]
    constructor <;> ring

end RealQT

open RealQT in
theorem solution (n : ℕ) (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (Ibar n).submatrix (fun x => x ∘ σ) (fun x => x ∘ σ) = Ibar n ∧
    (Jbar n).submatrix (fun x => x ∘ σ) (fun x => x ∘ σ) = Jbar n := by
  have key : ∀ x y : Fin n → Fin 2, rqC n (x ∘ σ) (y ∘ σ) = rqC n x y := by
    intro x y; unfold rqC; congr 1
    exact Equiv.prod_comp σ (fun i => rqW (x i) (y i))
  constructor <;> ext x y <;> simp only [Matrix.submatrix_apply]
  · rw [(rq_closed n hn _ _).1, (rq_closed n hn _ _).1, key]
  · rw [(rq_closed n hn _ _).2, (rq_closed n hn _ _).2, key]
