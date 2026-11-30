-- Prove2me | solution 1 for ClassNumberFormula.ideals_norm_mul_equiv_prod
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T12:15:47.349679+00:00
-- url     : https://prove2.me/submissions/1ab8e817-c6fe-409f-b213-03623aaf5832

import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Logic.Equiv.Defs
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_7c.hex_e7.Thm_ClassNumberFormula_absNorm_mul_eq_of_coprime_norms
import Theorems.hex_61.hex_f3.Thm_ClassNumberFormula_exists_eq_mul_of_absNorm_mul_coprime
import Theorems.hex_8f.hex_5a.Thm_ClassNumberFormula_eq_of_mul_eq_of_absNorm_coprime

set_option autoImplicit false
set_option linter.unusedVariables false

open NumberField

/-- CRT/UFD bijection: ideals of norm `mn` ↔ pairs of norms `m` and `n` when `gcd(m,n)=1`. -/
theorem solution (K : Type*) [Field K] [NumberField K]
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : Nat.Coprime m n) :
    Nonempty
      ({I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} ≃
        {I : Ideal (𝓞 K) // Ideal.absNorm I = m} ×
          {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) := by
  classical
  let S := {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n}
  let Sm := {I : Ideal (𝓞 K) // Ideal.absNorm I = m}
  let Sn := {I : Ideal (𝓞 K) // Ideal.absNorm I = n}
  -- Multiply pair → ideal of norm mn.
  let ofProd : Sm × Sn → S := fun p =>
    ⟨p.1.1 * p.2.1, by
      rw [ClassNumberFormula.absNorm_mul_eq_of_coprime_norms K p.1.1 p.2.1, p.1.2, p.2.2]⟩
  -- Factor ideal of norm mn → pair (existence child).
  let toProd : S → Sm × Sn := fun s =>
    let h := ClassNumberFormula.exists_eq_mul_of_absNorm_mul_coprime K hm hn hmn s.1 s.2
    let I := Classical.choose h
    let hI := Classical.choose_spec h
    let J := Classical.choose hI
    let hJ := Classical.choose_spec hI
    (⟨I, hJ.2.1⟩, ⟨J, hJ.2.2⟩)
  have h_of_to : ∀ s : S, ofProd (toProd s) = s := by
    intro s
    apply Subtype.ext
    -- ofProd(toProd s) = I*J = s.1 by choose_spec
    change (toProd s).1.1 * (toProd s).2.1 = s.1
    dsimp [toProd]
    -- unfold chooses
    set h := ClassNumberFormula.exists_eq_mul_of_absNorm_mul_coprime K hm hn hmn s.1 s.2
    set I := Classical.choose h
    set hI := Classical.choose_spec h
    set J := Classical.choose hI
    set hJ := Classical.choose_spec hI
    exact hJ.1
  have h_to_of : ∀ p : Sm × Sn, toProd (ofProd p) = p := by
    intro p
    -- toProd(I*J) = (I',J') with I'*J'=I*J and norms; uniqueness ⇒ I'=I, J'=J
    apply Prod.ext
    · apply Subtype.ext
      -- extract equality of first components via uniqueness child
      set s := ofProd p
      set h := ClassNumberFormula.exists_eq_mul_of_absNorm_mul_coprime K hm hn hmn s.1 s.2
      set I' := Classical.choose h
      set hI := Classical.choose_spec h
      set J' := Classical.choose hI
      set hJ := Classical.choose_spec hI
      have hunq := ClassNumberFormula.eq_of_mul_eq_of_absNorm_coprime K hmn
        I' J' p.1.1 p.2.1 hJ.2.1 hJ.2.2 p.1.2 p.2.2 (hJ.1.trans rfl)
      -- hJ.1 : I'*J' = s.1 = p.1*p.2
      have : I' * J' = p.1.1 * p.2.1 := by
        simpa [s, ofProd] using hJ.1
      have hunq' := ClassNumberFormula.eq_of_mul_eq_of_absNorm_coprime K hmn
        I' J' p.1.1 p.2.1 hJ.2.1 hJ.2.2 p.1.2 p.2.2 this
      exact hunq'.1
    · apply Subtype.ext
      set s := ofProd p
      set h := ClassNumberFormula.exists_eq_mul_of_absNorm_mul_coprime K hm hn hmn s.1 s.2
      set I' := Classical.choose h
      set hI := Classical.choose_spec h
      set J' := Classical.choose hI
      set hJ := Classical.choose_spec hI
      have : I' * J' = p.1.1 * p.2.1 := by
        simpa [s, ofProd] using hJ.1
      have hunq' := ClassNumberFormula.eq_of_mul_eq_of_absNorm_coprime K hmn
        I' J' p.1.1 p.2.1 hJ.2.1 hJ.2.2 p.1.2 p.2.2 this
      exact hunq'.2
  exact ⟨{
    toFun := toProd
    invFun := ofProd
    left_inv := h_of_to
    right_inv := h_to_of
  }⟩
