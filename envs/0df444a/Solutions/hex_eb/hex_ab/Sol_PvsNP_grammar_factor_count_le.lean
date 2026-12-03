-- Prove2me | solution 1 for PvsNP.grammar_factor_count_le
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-03T00:21:11.81939+00:00
-- url     : https://prove2.me/submissions/f2da1aa9-cdb2-4915-b749-bc2dd5f90c4d

import Mathlib

set_option autoImplicit false

namespace GrammarFactorSubmission

private theorem take_drop_infix {α : Type} (w : List α) (i k : ℕ) :
    (w.drop i).take k <:+: w := by
  refine ⟨w.take i, (w.drop i).drop k, ?_⟩
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

private theorem infix_append_or_boundary {α : Type} {fragment left right : List α}
    (occurs : fragment <:+: left ++ right) :
    fragment <:+: left ∨ fragment <:+: right ∨
      ∃ j, 1 ≤ j ∧ j < fragment.length ∧
        fragment = left.drop (left.length - j) ++ right.take (fragment.length - j) := by
  obtain ⟨before, after, placed⟩ := occurs
  have represented : fragment = ((left ++ right).drop before.length).take fragment.length := by
    rw [← placed, List.append_assoc, List.drop_left, List.take_left]
  by_cases outside : left.length ≤ before.length
  · right
    left
    rw [List.drop_append, List.drop_eq_nil_of_le outside, List.nil_append] at represented
    rw [represented]
    exact take_drop_infix right _ _
  · have begins : before.length ≤ left.length := by omega
    rw [List.drop_append_of_le_length begins] at represented
    by_cases ends : fragment.length ≤ left.length - before.length
    · left
      have ends' : fragment.length ≤ (left.drop before.length).length := by
        simpa only [List.length_drop] using ends
      rw [List.take_append_of_le_length ends'] at represented
      rw [represented]
      exact take_drop_infix left _ _
    · right
      right
      let j := left.length - before.length
      have lengthLeft : (left.drop before.length).length = j := List.length_drop
      have leftFits : (left.drop before.length).length ≤ fragment.length := by
        rw [lengthLeft]
        omega
      refine ⟨j, by dsimp [j]; omega, by dsimp [j]; omega, ?_⟩
      rw [List.take_append, List.take_of_length_le leftFits, lengthLeft] at represented
      simpa only [show left.length - j = before.length by dsimp [j]; omega] using represented

/-- Every factor of length at least two comes from a particular concatenation
boundary and a choice of how many of its symbols lie to the left.
The productions are listed in dependency order. -/
theorem grammar_factor_count_le {α : Type} [DecidableEq α] (g k : ℕ)
    (expand : Fin g → List α) (leftChild rightChild : Fin g → Fin g)
    (rules : ∀ i, (expand i).length ≤ 1 ∨
      (leftChild i).val < i.val ∧ (rightChild i).val < i.val ∧
        expand i = expand (leftChild i) ++ expand (rightChild i))
    (root : Fin g) (factors : Finset (List α)) (nontrivial : 2 ≤ k)
    (occurs : ∀ w ∈ factors, w.length = k ∧ w <:+: expand root) :
    factors.card ≤ g * (k - 1) := by
  let boundary (p : Fin g × Fin (k - 1)) :=
    let l := expand (leftChild p.1)
    let r := expand (rightChild p.1)
    l.drop (l.length - (p.2.val + 1)) ++ r.take (k - (p.2.val + 1))
  let candidates : Finset (List α) := Finset.univ.image boundary
  have hasBoundary (w : List α) (size : w.length = k) (i : Fin g)
      (inside : w <:+: expand i) : w ∈ candidates := by
    generalize index : i.val = n
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      rcases rules i with terminal | ⟨ll, rr, expandRule⟩
      · have := inside.length_le
        omega
      · rw [expandRule] at inside
        rcases infix_append_or_boundary inside with inLeft | inRight | ⟨j, pos, small, format⟩
        · exact ih (leftChild i).val (index ▸ ll) (leftChild i) inLeft rfl
        · exact ih (rightChild i).val (index ▸ rr) (rightChild i) inRight rfl
        · let cut : Fin (k - 1) := ⟨j - 1, by omega⟩
          have restored : cut.val + 1 = j := by dsimp [cut]; omega
          refine Finset.mem_image.mpr ⟨(i, cut), Finset.mem_univ _, ?_⟩
          simpa only [boundary, restored, ← size] using format.symm
  calc
    factors.card ≤ candidates.card :=
      Finset.card_le_card (fun w hw => hasBoundary w (occurs w hw).1 root (occurs w hw).2)
    _ ≤ (Finset.univ : Finset (Fin g × Fin (k - 1))).card := Finset.card_image_le
    _ = g * (k - 1) := by simp

/-- A grammar containing every length-k word needs enough boundaries to
account for all independent choices of the k symbols. -/
theorem alphabet_power_le_grammar_factor_capacity {α : Type} [Fintype α] [DecidableEq α]
    (g k : ℕ) (expand : Fin g → List α) (leftChild rightChild : Fin g → Fin g)
    (rules : ∀ i, (expand i).length ≤ 1 ∨
      (leftChild i).val < i.val ∧ (rightChild i).val < i.val ∧
        expand i = expand (leftChild i) ++ expand (rightChild i))
    (root : Fin g) (nontrivial : 2 ≤ k)
    (contains : ∀ word : Fin k → α, List.ofFn word <:+: expand root) :
    (Fintype.card α)^k ≤ g*(k-1) := by
  let factors := (Finset.univ : Finset (Fin k → α)).image List.ofFn
  have allOccurs (w : List α) (member : w ∈ factors) :
      w.length = k ∧ w <:+: expand root := by
    obtain ⟨word, _, rfl⟩ := Finset.mem_image.mp member
    exact ⟨List.length_ofFn, contains word⟩
  have full : factors.card = (Fintype.card α)^k := by
    unfold factors
    rw [Finset.card_image_of_injective _ List.ofFn_injective]
    simp
  rw [← full]
  exact grammar_factor_count_le g k expand leftChild rightChild rules root factors nontrivial allOccurs

end GrammarFactorSubmission

theorem solution {α : Type} [DecidableEq α] (g k : ℕ)
    (expand : Fin g → List α) (leftChild rightChild : Fin g → Fin g)
    (rules : ∀ i, (expand i).length ≤ 1 ∨
      (leftChild i).val < i.val ∧ (rightChild i).val < i.val ∧
        expand i = expand (leftChild i) ++ expand (rightChild i))
    (root : Fin g) (factors : Finset (List α)) (nontrivial : 2 ≤ k)
    (occurs : ∀ w ∈ factors, w.length = k ∧ w <:+: expand root) :
    factors.card ≤ g * (k - 1) := by
  exact GrammarFactorSubmission.grammar_factor_count_le g k expand leftChild rightChild rules root factors nontrivial occurs

#print axioms solution
