-- Prove2me | solution 1 for Liu2026.kraus_span
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:45:36.448881+00:00
-- url     : https://prove2.me/submissions/ee183074-f9ee-42b3-b6d2-2c9de884d625

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
set_option autoImplicit false
set_option autoImplicit false
namespace Liu2026
open Matrix
open scoped ComplexOrder

theorem sqrt2c : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem sqrt2c_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [sq, sqrt2c]

theorem kprod (b c : Fin 2) :
    (Ekr b)ᴴ * Ekr c = Matrix.diagonal (fun a => star (vrec a b) * vrec a c) := by
  unfold Ekr
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rfl

theorem Fdiag (a : Fin 4) : F a = Matrix.diagonal (Pi.single a 1) := by
  unfold F; rw [Matrix.diagonal_single]

theorem kF2 : F (2 : Fin 4) = (Ekr 0)ᴴ * Ekr 1 + (Ekr 1)ᴴ * Ekr 0 := by
  rw [kprod, kprod, Matrix.diagonal_add, Fdiag]
  congr 1
  funext a
  fin_cases a <;> simp [vrec, div_eq_mul_inv, Complex.conj_I, Fin.ext_iff]
  all_goals ring_nf
  rw [inv_pow, sqrt2c_sq]; norm_num

theorem kF3 : F (3 : Fin 4) = (-Complex.I) • ((Ekr 0)ᴴ * Ekr 1 - (Ekr 1)ᴴ * Ekr 0) := by
  rw [kprod, kprod, Matrix.diagonal_sub, ← Matrix.diagonal_smul, Fdiag]
  congr 1
  funext a
  fin_cases a <;> simp [vrec, div_eq_mul_inv, Complex.conj_I, Fin.ext_iff]
  all_goals (ring_nf; norm_num [sqrt2c_sq, Complex.I_sq])

theorem kF0 : F (0 : Fin 4) = (Ekr 0)ᴴ * Ekr 0 - (1 / 2 : ℂ) • (F 2 + F 3) := by
  rw [kprod, Fdiag, Fdiag, Fdiag, Matrix.diagonal_add, ← Matrix.diagonal_smul,
    Matrix.diagonal_sub]
  congr 1
  funext a
  fin_cases a <;> simp [vrec, div_eq_mul_inv, Pi.single_apply, Fin.ext_iff] <;>
    ring_nf <;> norm_num [sqrt2c_sq, Complex.I_sq]

theorem kF1 : F (1 : Fin 4) = (Ekr 1)ᴴ * Ekr 1 - (1 / 2 : ℂ) • (F 2 + F 3) := by
  rw [kprod, Fdiag, Fdiag, Fdiag, Matrix.diagonal_add, ← Matrix.diagonal_smul,
    Matrix.diagonal_sub]
  congr 1
  funext a
  fin_cases a <;> simp [vrec, div_eq_mul_inv, Complex.conj_I, Pi.single_apply, Fin.ext_iff] <;>
    ring_nf <;> norm_num [sqrt2c_sq, Complex.I_sq]


theorem kraus_span_arch :
    Submodule.span ℂ (Set.range (fun bc : Fin 2 × Fin 2 => (Ekr bc.1)ᴴ * Ekr bc.2)) =
      diagAlg 4 := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro X ⟨⟨b, c⟩, rfl⟩
    intro i j hij
    simp only [kprod]
    exact Matrix.diagonal_apply_ne _ hij
  · intro X hX
    set V := Submodule.span ℂ (Set.range (fun bc : Fin 2 × Fin 2 => (Ekr bc.1)ᴴ * Ekr bc.2))
    have hM : ∀ b c : Fin 2, (Ekr b)ᴴ * Ekr c ∈ V := fun b c =>
      Submodule.subset_span ⟨(b, c), rfl⟩
    have h2 : F (2 : Fin 4) ∈ V := by rw [kF2]; exact V.add_mem (hM 0 1) (hM 1 0)
    have h3 : F (3 : Fin 4) ∈ V := by
      rw [kF3]; exact V.smul_mem _ (V.sub_mem (hM 0 1) (hM 1 0))
    have h0 : F (0 : Fin 4) ∈ V := by
      rw [kF0]; exact V.sub_mem (hM 0 0) (V.smul_mem _ (V.add_mem h2 h3))
    have h1 : F (1 : Fin 4) ∈ V := by
      rw [kF1]; exact V.sub_mem (hM 1 1) (V.smul_mem _ (V.add_mem h2 h3))
    have hF : ∀ a, F a ∈ V := by
      intro a; fin_cases a
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    have hX' : X = ∑ a, X a a • F a := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, F, Matrix.single_apply, smul_eq_mul]
      by_cases h : i = j
      · subst h; simp
      · rw [hX i j h]
        symm
        apply Finset.sum_eq_zero
        intro x _
        rw [if_neg, mul_zero]
        rintro ⟨rfl, rfl⟩
        exact h rfl
    rw [hX']
    exact V.sum_mem (fun a _ => V.smul_mem _ (hF a))

end Liu2026

open Matrix

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Liu2026 in
theorem solution :
    Submodule.span ℂ (Set.range (fun bc : Fin 2 × Fin 2 => (Ekr bc.1)ᴴ * Ekr bc.2)) =
      diagAlg 4 := by
  apply Liu2026.kraus_span_arch <;> assumption
