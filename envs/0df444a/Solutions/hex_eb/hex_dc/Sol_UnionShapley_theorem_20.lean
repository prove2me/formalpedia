-- Prove2me | solution 1 for UnionShapley.theorem_20
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T03:19:30.866017+00:00
-- url     : https://prove2.me/submissions/6a05c9f7-4266-4af0-af0f-a4e63e512f1c

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core
namespace UnionShapley

/-- Kępczyński–Skibski, Theorem 20, on the nonempty domain of the two group values. -/
theorem _root_.solution (N : Finset ℕ) (v : Game) (S : Finset ℕ) (hSN : S ⊆ N)
    (hS : S.Nonempty) :
    unionShapley N v S =
      ∑ T ∈ S.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (T.card - 1) * intersectionShapley N v T := by
  unfold unionShapley intersectionShapley GroupValue.ofFormula
  dsimp only
  simp_rw [Finset.mul_sum]
  have hrhs :
      ∑ T ∈ S.powerset.filter Finset.Nonempty,
        ∑ U ∈ N.powerset.filter (fun U => T ⊆ U), (-1 : ℝ) ^ (T.card - 1) * (dividend (restrictGame N v) U / U.card) =
      ∑ U ∈ N.powerset,
        (∑ T ∈ (S ∩ U).powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (T.card - 1)) *
          (dividend (restrictGame N v) U / U.card) := by
    simp_rw [Finset.sum_mul]
    have h1 : ∀ T ∈ S.powerset.filter Finset.Nonempty,
        ∑ U ∈ N.powerset.filter (fun U => T ⊆ U), (-1 : ℝ) ^ (T.card - 1) * (dividend (restrictGame N v) U / U.card) =
        ∑ U ∈ N.powerset, if T ⊆ U then (-1 : ℝ) ^ (T.card - 1) * (dividend (restrictGame N v) U / U.card) else 0 :=
      fun T _ => Finset.sum_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
    tauto
  rw [hrhs]
  have hie : ∀ (A : Finset ℕ),
      ∑ T ∈ A.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (T.card - 1) = if A.Nonempty then 1 else 0 := by
    intro A
    by_cases hA : A.Nonempty
    · rw [if_pos hA]
      have hpow : ∑ R ∈ A.powerset, (-1 : ℝ) ^ R.card = 0 := by
        obtain ⟨a, ha⟩ := hA
        have hAeq : A = insert a (A.erase a) := (Finset.insert_erase ha).symm
        have hnot : a ∉ A.erase a := Finset.notMem_erase a A
        rw [hAeq, Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.sum_image]
          · rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun R hR => ?_
            have haR : a ∉ R := fun h => hnot (Finset.mem_powerset.mp hR h)
            rw [Finset.card_insert_of_notMem haR, pow_succ]
            ring
          · intro R₁ hR₁ R₂ hR₂ hEq
            have h1 : a ∉ R₁ := fun h => hnot (Finset.mem_powerset.mp hR₁ h)
            have h2 : a ∉ R₂ := fun h => hnot (Finset.mem_powerset.mp hR₂ h)
            have := congrArg (fun X => X.erase a) hEq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · rw [Finset.disjoint_left]
          intro R hR1 hR2
          rw [Finset.mem_image] at hR2
          obtain ⟨R', _, rfl⟩ := hR2
          exact hnot (Finset.mem_powerset.mp hR1 (Finset.mem_insert_self a R'))
      have hsplit : ∑ R ∈ A.powerset, (-1 : ℝ) ^ R.card =
          1 + ∑ T ∈ A.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ T.card := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.empty_subset A))]
        simp only [Finset.card_empty, pow_zero]
        congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext T; simp [Finset.nonempty_iff_ne_empty]; tauto
      have hneg : ∑ T ∈ A.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ T.card =
          -(∑ T ∈ A.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (T.card - 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [Finset.mem_filter] at hT
        have hpos : 1 ≤ T.card := Finset.card_pos.mpr hT.2
        have : T.card = (T.card - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [pow_succ]
        ring
      linarith
    · rw [if_neg hA]
      have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      subst hA0
      refine Finset.sum_eq_zero fun T hT => by simp only [Finset.mem_filter, Finset.powerset_empty, Finset.mem_singleton] at hT; rcases hT with ⟨rfl, hne⟩; simp at hne
  simp_rw [hie]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun U _ => ?_
  split_ifs <;> simp

end UnionShapley

