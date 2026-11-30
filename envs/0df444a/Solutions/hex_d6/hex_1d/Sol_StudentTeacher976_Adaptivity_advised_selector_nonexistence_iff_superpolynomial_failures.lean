-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.advised_selector_nonexistence_iff_superpolynomial_failures
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T15:50:01.411163+00:00
-- url     : https://prove2.me/submissions/c13a95b6-3a06-4e3e-a16b-ce603b70d5df

import Theorems.hex_8e.hex_c8.Thm_StudentTeacher976_Adaptivity_polynomially_many_selector_failures_can_be_repaired_with_advice
import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SearchErrorCharacterization
open QAdvFew.PoQOracle
private theorem words_spec (n : ℕ) (w : Word) : w∈wordsOfLength n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength,List.length_eq_zero_iff]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons b w => cases b <;> simp [wordsOfLength,ih]

private theorem words_count (n : ℕ) : (wordsOfLength n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordsOfLength,ih,pow_succ,Nat.mul_two]

theorem criterion (i : ℕ) (R : SearchRelation) (b : Polynomial ℕ)
    (htotal : ∀ x,∃ y,R x y ∧ y.length≤b.eval x.length) :
    (¬ ∃ f : Word → Word,AdviceComputations.InFPAdvice i f ∧ ∀ x,R x (f x)) ↔
      ∀ f : Word → Word,AdviceComputations.InFPAdvice i f →
        ∀ (p : Polynomial ℕ) (N : ℕ),∃ (n : ℕ) (V : Finset Word),
          0<n ∧ N≤n ∧ (∀ x∈V,x.length=n ∧ ¬ R x (f x)) ∧ p.eval n<V.card := by
  classical
  constructor
  · intro hhard f hf p N
    by_contra hno
    let cut := max 1 N
    let err := fun n => (wordsOfLength n).toFinset.filter
      (fun x => ¬ R x (f x))
    have herr (n : ℕ) (x : Word) : x∈err n ↔
        x.length=n ∧ ¬ R x (f x) := by
      simp [err,words_spec]
    have hsmall (n : ℕ) (hn : cut≤n) : (err n).card≤p.eval n := by
      by_contra hlarge
      apply hno
      refine ⟨n,err n,by dsimp [cut] at hn; omega,by dsimp [cut] at hn; omega,?_,by omega⟩
      intro x hx
      exact (herr n x).mp hx
    have hupper (n : ℕ) : (err n).card≤2^n := by
      calc
        _ ≤ (wordsOfLength n).toFinset.card := Finset.card_filter_le _ _
        _ ≤ (wordsOfLength n).length := List.toFinset_card_le (wordsOfLength n)
        _ = 2^n := words_count n
    let C := fun n => (err n).toList
    have hcount (n : ℕ) : (C n).length≤(p+Polynomial.C (2^cut)).eval n := by
      simp only [C,Finset.length_toList,Polynomial.eval_add,Polynomial.eval_C]
      by_cases hn : cut≤n
      · exact (hsmall n hn).trans (Nat.le_add_right _ _)
      · have hp : 2^n≤2^cut := Nat.pow_le_pow_right (by omega) (by omega)
        exact ((hupper n).trans hp).trans (Nat.le_add_left _ _)
    have hcorrect (x : Word) (hx : x∉C x.length) : R x (f x) := by
      by_contra he
      apply hx
      have hm : x∈err x.length := (herr x.length x).mpr ⟨rfl,he⟩
      simpa only [C,Finset.mem_toList] using hm
    exact hhard (polynomially_many_selector_failures_can_be_repaired_with_advice i R b
      htotal f hf C (p+Polynomial.C (2^cut)) hcount hcorrect)
  · intro hmany hL
    obtain ⟨f,hf,hfs⟩ := hL
    obtain ⟨n,V,hn,hN,hV,hlarge⟩ := hmany f hf 0 0
    have hpos : 0<V.card := by simpa only [Polynomial.eval_zero] using hlarge
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
    exact (hV x hx).2 (hfs x)

end StudentTeacher976.Adaptivity.SearchErrorCharacterization
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) (b : Polynomial ℕ)
    (htotal : ∀ x,∃ y,R x y ∧ y.length≤b.eval x.length) :
    (¬ ∃ f : Word → Word,AdviceComputations.InFPAdvice i f ∧ ∀ x,R x (f x)) ↔
      ∀ f : Word → Word,AdviceComputations.InFPAdvice i f →
        ∀ (p : Polynomial ℕ) (N : ℕ),∃ (n : ℕ) (V : Finset Word),
          0<n ∧ N≤n ∧ (∀ x∈V,x.length=n ∧ ¬ R x (f x)) ∧ p.eval n<V.card := SearchErrorCharacterization.criterion i R b htotal
end
