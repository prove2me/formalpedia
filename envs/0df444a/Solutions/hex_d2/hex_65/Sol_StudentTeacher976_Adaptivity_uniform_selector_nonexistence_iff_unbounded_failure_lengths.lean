-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.uniform_selector_nonexistence_iff_unbounded_failure_lengths
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T16:50:47.812477+00:00
-- url     : https://prove2.me/submissions/d141be32-6f80-43a8-94c7-0ec9b5d49d1d

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Theorems.hex_e7.hex_b9.Thm_StudentTeacher976_Adaptivity_uniform_oracle_finite_word_update

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.UniformSearchErrorCharacterization
open QAdvFew.PoQOracle
private theorem words_spec (n : ℕ) (w : Word) : w∈wordsOfLength n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength,List.length_eq_zero_iff]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons b w => cases b <;> simp [wordsOfLength,ih]
theorem criterion (i : ℕ) (R : SearchRelation) (htotal : ∀ x,∃ y,R x y) :
    (¬ ∃ g : Word → Word,InFP i g ∧ ∀ x,R x (g x)) ↔
      ∀ f : Word → Word,InFP i f → ∀ N : ℕ,∃ x : Word,
        0<x.length ∧ N≤x.length ∧ ¬ R x (f x) := by
  classical
  constructor
  · intro hhard f hf N
    by_contra hnone
    let cut := max 1 N
    let S : Finset Word := ((List.range cut).flatMap wordsOfLength).toFinset
    let w := fun x => Classical.choose (htotal x)
    have hw (x : Word) : R x (w x) := Classical.choose_spec (htotal x)
    let g := fun x => if x∈S then w x else f x
    apply hhard
    refine ⟨g,uniform_oracle_finite_word_update i f w hf S,?_⟩
    intro x
    by_cases hx : x∈S
    · simpa only [g,if_pos hx] using hw x
    · have hlarge : cut≤x.length := by
        by_contra hn
        apply hx
        apply List.mem_toFinset.mpr
        apply List.mem_flatMap.mpr
        exact ⟨x.length,List.mem_range.mpr (by omega),(words_spec _ _).mpr rfl⟩
      have hgood : R x (f x) := by
        by_contra hbad
        exact hnone ⟨x,by dsimp [cut] at hlarge;omega,by dsimp [cut] at hlarge;omega,hbad⟩
      simpa only [g,if_neg hx] using hgood
  · intro hmany hselector
    obtain ⟨f,hf,hfs⟩ := hselector
    obtain ⟨x,hpos,hN,hbad⟩ := hmany f hf 0
    exact hbad (hfs x)
end StudentTeacher976.Adaptivity.UniformSearchErrorCharacterization
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) (htotal : ∀ x,∃ y,R x y) :
    (¬ ∃ g : Word → Word,InFP i g ∧ ∀ x,R x (g x)) ↔
      ∀ f : Word → Word,InFP i f → ∀ N : ℕ,∃ x : Word,
        0<x.length ∧ N≤x.length ∧ ¬ R x (f x) := UniformSearchErrorCharacterization.criterion i R htotal
end
