-- Prove2me | solution 1 for PvsNP.trimmed_cofactorCoeff
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T10:06:57.402099+00:00
-- url     : https://prove2.me/submissions/2e51b4f1-8920-4690-b138-df57b22f8755

import Mathlib

set_option autoImplicit false

namespace TrimmedCofactorProof

variable {I A : Type} [DecidableEq I] [AddCommMonoid A]

/-- Subset sums are the Boolean coefficient transform in characteristic
two. The pin is the set of fixed coordinates assigned one. -/
def cofactorCoeff (f : Finset I → A) (pin monomial : Finset I) : A :=
  ∑ probe ∈ monomial.powerset, f (pin ∪ probe)

private theorem recover_inter {left right a b : Finset I} (apart : Disjoint left right)
    (subA : a ⊆ left) (subB : b ⊆ right) : (a ∪ b) ∩ left = a := by
  ext i
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨inA | inB, inside⟩
    · exact inA
    · exact (Finset.disjoint_left.mp apart inside (subB inB)).elim
  · exact fun inA => ⟨Or.inl inA, subA inA⟩

/-- Extracting a coefficient on two disjoint sets of variables is the
same as extracting the single coefficient indexed by their union. -/
theorem split_cofactorCoeff (f : Finset I → A) (pin restored residual : Finset I)
    (apart : Disjoint restored residual) :
    (∑ probe ∈ restored.powerset, cofactorCoeff f (pin ∪ probe) residual) =
      cofactorCoeff f pin (restored ∪ residual) := by
  classical
  unfold cofactorCoeff
  rw [← Finset.sum_product restored.powerset residual.powerset
    (fun pr : Finset I × Finset I => f ((pin ∪ pr.1) ∪ pr.2))]
  refine Finset.sum_bij (fun pr _ => pr.1 ∪ pr.2) ?_ ?_ ?_ ?_
  · intro pr mem
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp mem
    apply Finset.mem_powerset.mpr
    exact Finset.union_subset_union (Finset.mem_powerset.mp hl) (Finset.mem_powerset.mp hr)
  · intro a ha b hb same
    obtain ⟨hla,hra⟩ := Finset.mem_product.mp ha
    obtain ⟨hlb,hrb⟩ := Finset.mem_product.mp hb
    change a.1 ∪ a.2 = b.1 ∪ b.2 at same
    apply Prod.ext
    · rw [← recover_inter apart (Finset.mem_powerset.mp hla) (Finset.mem_powerset.mp hra),
        same, recover_inter apart (Finset.mem_powerset.mp hlb) (Finset.mem_powerset.mp hrb)]
    · rw [← recover_inter apart.symm (Finset.mem_powerset.mp hra) (Finset.mem_powerset.mp hla),
        Finset.union_comm a.2 a.1, same, Finset.union_comm b.1 b.2,
        recover_inter apart.symm (Finset.mem_powerset.mp hrb) (Finset.mem_powerset.mp hlb)]
  · intro whole mem
    have inside := Finset.mem_powerset.mp mem
    refine ⟨(whole ∩ restored, whole ∩ residual), Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
    exact (Finset.inter_union_distrib_left whole restored residual).symm.trans
      (Finset.inter_eq_left.mpr inside)
  · intro pr _
    rw [Finset.union_assoc]

/-- Reinstating a set of specialized variables needs only child
coefficients inside the combined boundary-weight and residual-degree
budget. Values outside that budget can be unspecified. -/
theorem trimmed_cofactorCoeff (f : Finset I → A) (stored : Finset I → Finset I → A)
    (pin restored residual : Finset I) (limit : ℕ)
    (apart : Disjoint restored residual)
    (fit : pin.card + (restored ∪ residual).card ≤ limit)
    (valid : ∀ p monomial, p.card + monomial.card ≤ limit →
      stored p monomial = cofactorCoeff f p monomial) :
    (∑ probe ∈ restored.powerset, stored (pin ∪ probe) residual) =
      cofactorCoeff f pin (restored ∪ residual) := by
  rw [← split_cofactorCoeff f pin restored residual apart]
  apply Finset.sum_congr rfl
  intro probe mem
  apply valid
  have smaller := Finset.card_le_card (Finset.mem_powerset.mp mem)
  have unionCap := Finset.card_union_le pin probe
  have separated := Finset.card_union_of_disjoint apart
  omega

end TrimmedCofactorProof

theorem solution {I A : Type} [DecidableEq I] [AddCommMonoid A] (f : Finset I → A) (stored : Finset I → Finset I → A)
    (pin restored residual : Finset I) (limit : ℕ)
    (apart : Disjoint restored residual)
    (fit : pin.card + (restored ∪ residual).card ≤ limit)
    (valid : ∀ p monomial, p.card + monomial.card ≤ limit →
      stored p monomial = (∑ probe ∈ monomial.powerset, f (p ∪ probe))) :
    (∑ probe ∈ restored.powerset, stored (pin ∪ probe) residual) =
      ∑ probe ∈ (restored ∪ residual).powerset, f (pin ∪ probe) := by
  exact TrimmedCofactorProof.trimmed_cofactorCoeff f stored pin restored residual limit apart fit valid

#print axioms solution
