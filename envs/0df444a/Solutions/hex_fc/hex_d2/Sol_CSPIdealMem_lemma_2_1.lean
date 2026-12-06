-- Prove2me | solution 1 for CSPIdealMem.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T07:33:49.117267+00:00
-- url     : https://prove2.me/submissions/7dc69a46-b49a-4973-a66a-88fe5ae548e9

import Mathlib
import Definitions.hex_17.hex_53.Def_CSPIdealMem_GenIdeal

set_option autoImplicit false

namespace CSP21
open Classical Finset CSPIdealMem MvPolynomial

variable {D : Finset ℚ}

lemma cn {n : ℕ} (hD : D.Nonempty) (p : MvPolynomial (Fin n) ℚ)
    (hp : ∀ ψ : Fin n → D, eval (fun x => ((ψ x : D) : ℚ)) p = 0) :
    p ∈ Ideal.span (Set.range (gD D (n := n))) := by
  obtain ⟨h, -, hh⟩ := combinatorial_nullstellensatz_exists_linearCombination
    (fun _ : Fin n => D) (fun _ => hD) p (fun x hx => hp (fun i => ⟨x i, hx i⟩))
  rw [hh]
  exact (Finsupp.mem_span_range_iff_exists_finsupp).2 ⟨h, rfl⟩

lemma ell_eval {n : ℕ} (a : D) (i : Fin n) (ψ : Fin n → ℚ) (hψ : ψ i ∈ D) :
    eval ψ (ell a (X i)) = if (a : ℚ) = ψ i then 1 else 0 := by
  unfold ell
  rw [map_prod]
  split_ifs with h
  · refine prod_eq_one fun b hb => ?_
    have hb' : b ≠ (a : ℚ) := (mem_erase.1 hb).1
    have : (a : ℚ) - b ≠ 0 := sub_ne_zero.2 (Ne.symm hb')
    simp only [map_mul, eval_C, map_sub, eval_X, ← h]
    field_simp
  · refine prod_eq_zero (i := ψ i) (mem_erase.2 ⟨Ne.symm h, hψ⟩) ?_
    simp

lemma ell_eval' {n : ℕ} (a : D) (i : Fin n) (ψ : Fin n → D) :
    eval (fun x => ((ψ x : D) : ℚ)) (ell a (X i)) = if (a : ℚ) = ψ i then 1 else 0 :=
  ell_eval a i _ (ψ i).2

/-- the Lagrange basis polynomial of a point -/
noncomputable def L {n : ℕ} (φ : Fin n → D) : MvPolynomial (Fin n) ℚ := ∏ i, ell (φ i) (X i)

lemma L_eval {n : ℕ} (φ ψ : Fin n → D) :
    eval (fun x => ((ψ x : D) : ℚ)) (L φ) = if φ = ψ then 1 else 0 := by
  unfold L
  rw [map_prod]
  simp only [ell_eval']
  rw [prod_ite_zero, prod_const_one]
  congr 1
  apply propext
  constructor
  · intro h; funext i; exact Subtype.ext (h i (mem_univ _))
  · rintro rfl i _; rfl

lemma hR_eval {Γ : ConstraintLanguage D} {n : ℕ} (c : Σ i : Γ.ι, Fin (Γ.arity i) → Fin n)
    (ψ : Fin n → D) :
    eval (fun x => ((ψ x : D) : ℚ)) (hR c) = if ψ ∘ c.2 ∉ Γ.rel c.1 then 1 else 0 := by
  unfold hR
  rw [map_sum]
  simp only [map_prod, ell_eval']
  have e : ∀ a : Fin (Γ.arity c.1) → D,
      (∏ j, if ((a j : D) : ℚ) = ((ψ (c.2 j) : D) : ℚ) then (1 : ℚ) else 0) =
        if a = ψ ∘ c.2 then 1 else 0 := by
    intro a
    rw [prod_ite_zero, prod_const_one]
    congr 1
    apply propext
    constructor
    · intro h; funext j; exact Subtype.ext (h j (mem_univ _))
    · rintro rfl j _; rfl
  simp only [e]
  rw [sum_ite_eq']
  simp

lemma span_le {Γ : ConstraintLanguage D} (P : Instance Γ) :
    Ideal.span (Set.range (gD D (n := P.n))) ≤ genIdeal P :=
  Ideal.span_mono Set.subset_union_left

lemma L_mem {Γ : ConstraintLanguage D} (hD : D.Nonempty) (P : Instance Γ) (φ : Fin P.n → D)
    (hφ : φ ∉ Sol P) : L φ ∈ genIdeal P := by
  simp only [Sol, Set.mem_ofPred_eq, not_forall] at hφ
  obtain ⟨c, hc, hnot⟩ := hφ
  have hRmem : hR c ∈ genIdeal P := Ideal.subset_span (Or.inr ⟨c, hc, rfl⟩)
  have h1 : L φ * (1 - hR c) ∈ genIdeal P := by
    refine span_le P (cn hD _ fun ψ => ?_)
    rw [map_mul, map_sub, map_one, L_eval, hR_eval]
    by_cases h : φ = ψ
    · subst h; simp [hnot]
    · simp [h]
  have : L φ = L φ * (1 - hR c) + L φ * hR c := by ring
  rw [this]
  exact add_mem h1 (Ideal.mul_mem_left _ _ hRmem)

theorem part2 {Γ : ConstraintLanguage D} (hD : D.Nonempty) (P : Instance Γ)
    (f : MvPolynomial (Fin P.n) ℚ) :
    f ∈ genIdeal P ↔ ∀ φ ∈ Sol P, MvPolynomial.eval (fun x => ((φ x : D) : ℚ)) f = 0 := by
  constructor
  · intro hf φ hφ
    have hle : genIdeal P ≤ RingHom.ker (eval (fun x => ((φ x : D) : ℚ))) := by
      unfold genIdeal
      rw [Ideal.span_le]
      rintro g (⟨x, rfl⟩ | ⟨c, hc, rfl⟩)
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        unfold gD
        rw [map_prod]
        exact prod_eq_zero (i := ((φ x : D) : ℚ)) (φ x).2 (by simp)
      · rw [SetLike.mem_coe, RingHom.mem_ker, hR_eval, if_neg (not_not.2 (hφ c hc))]
    exact hle hf
  · intro hf
    set S : MvPolynomial (Fin P.n) ℚ :=
      ∑ φ : Fin P.n → D, C (eval (fun x => ((φ x : D) : ℚ)) f) * L φ
    have hQ : f - S ∈ genIdeal P := by
      refine span_le P (cn hD _ fun ψ => ?_)
      simp only [S, map_sub, map_sum, map_mul, eval_C, L_eval, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq']; simp
    have hS : S ∈ genIdeal P := by
      refine sum_mem fun φ _ => ?_
      by_cases hφ : φ ∈ Sol P
      · rw [hf φ hφ, map_zero, zero_mul]; exact zero_mem _
      · exact Ideal.mul_mem_left _ _ (L_mem hD P φ hφ)
    have : f = (f - S) + S := by ring
    rw [this]; exact add_mem hQ hS

theorem main (D : Finset ℚ) (hD : D.Nonempty) (Γ : ConstraintLanguage D) (P : Instance Γ) :
    (Sol P = ∅ ↔ (1 : MvPolynomial (Fin P.n) ℚ) ∈ genIdeal P) ∧
    ((1 : MvPolynomial (Fin P.n) ℚ) ∈ genIdeal P ↔ genIdeal P = ⊤) ∧
    ∀ f : MvPolynomial (Fin P.n) ℚ,
      f ∈ genIdeal P ↔ ∀ φ ∈ Sol P, MvPolynomial.eval (fun x => ((φ x : D) : ℚ)) f = 0 := by
  refine ⟨?_, (Ideal.eq_top_iff_one _).symm, part2 hD P⟩
  rw [part2 hD P]
  simp only [map_one, one_ne_zero, imp_false]
  exact Set.eq_empty_iff_forall_notMem

end CSP21

theorem solution (D : Finset ℚ) (hD : D.Nonempty) (Γ : CSPIdealMem.ConstraintLanguage D)
    (P : CSPIdealMem.Instance Γ) :
    (CSPIdealMem.Sol P = ∅ ↔ (1 : MvPolynomial (Fin P.n) ℚ) ∈ CSPIdealMem.genIdeal P) ∧
    ((1 : MvPolynomial (Fin P.n) ℚ) ∈ CSPIdealMem.genIdeal P ↔ CSPIdealMem.genIdeal P = ⊤) ∧
    ∀ f : MvPolynomial (Fin P.n) ℚ,
      f ∈ CSPIdealMem.genIdeal P ↔
        ∀ φ ∈ CSPIdealMem.Sol P, MvPolynomial.eval (fun x => ((φ x : D) : ℚ)) f = 0 :=
  CSP21.main D hD Γ P

#print axioms solution
