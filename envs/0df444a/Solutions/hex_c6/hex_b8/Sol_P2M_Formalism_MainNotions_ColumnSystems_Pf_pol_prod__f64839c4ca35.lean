-- Prove2me | solution 1 for P2M_Formalism_MainNotions_ColumnSystems_Pf_pol_prod__f64839c4ca35
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:42:17.991869+00:00
-- url     : https://prove2.me/submissions/fa32157d-8446-4a9c-966c-36c68d078077

import Mathlib.RingTheory.MvPolynomial.Basic

set_option autoImplicit false
noncomputable section
open MvPolynomial
variable {K : Type} [CommRing K] {ι : Type} {n : ℕ}

private theorem batchPolOne : (1 : MvPolynomial (ι × Fin n) K) ∈ MvPolynomial.restrictSupport K {m | ∀ i, ∑ c : Fin n, m (i, c) = 0} := by
  change MvPolynomial.monomial 0 (1 : K) ∈ MvPolynomial.restrictSupport K {m | ∀ i, ∑ c : Fin n, m (i, c) = 0}
  rw [MvPolynomial.monomial_mem_restrictSupport]
  left
  intro i
  simp

private theorem batchPolMul {d e : ι → ℕ} {p q : MvPolynomial (ι × Fin n) K}
    (hp : p ∈ MvPolynomial.restrictSupport K {m | ∀ i, ∑ c : Fin n, m (i, c) = d i}) (hq : q ∈ MvPolynomial.restrictSupport K {m | ∀ i, ∑ c : Fin n, m (i, c) = e i}) : p * q ∈ MvPolynomial.restrictSupport K {m | ∀ i, ∑ c : Fin n, m (i, c) = (d + e) i} := by
  classical
  rw [MvPolynomial.mem_restrictSupport_iff] at hp hq ⊢
  intro m hm i
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hm)
  simpa [Finset.sum_add_distrib] using congrArg₂ Nat.add (hp ha i) (hq hb i)

theorem solution {κ : Type} (s : Finset κ) (d : κ → ι → ℕ)
    (f : κ → MvPolynomial (ι × Fin n) K) (h : ∀ i ∈ s, f i ∈ MvPolynomial.restrictSupport K {m | ∀ j, ∑ c : Fin n, m (j, c) = d i j}) :
    ∏ i ∈ s, f i ∈ MvPolynomial.restrictSupport K {m | ∀ j, ∑ c : Fin n, m (j, c) = (∑ i ∈ s, d i) j} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (batchPolOne (K := K) (ι := ι) (n := n))
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact batchPolMul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

#print axioms solution
