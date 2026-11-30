-- Prove2me | solution 1 for NCFactorClosure607.Circuits.Aux.extractRight_consts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:08:17.063998+00:00
-- url     : https://prove2.me/submissions/0d2ed07a-6de1-4797-a5d5-db81dd1f327d

import Mathlib
import Definitions.hex_77.hex_b2.Def_NCFactorClosure607_Circuits_Extraction

open NCFactorClosure607.Circuits NCFactorClosure607.Circuits.Extraction

namespace NCFactorClosure607.Circuits.BAS

variable {F : Type*} [Field F] {X : Type*}

def Good (S : Set F) (l : List (Gate F X)) : Prop := ∀ a, Gate.const a ∈ l → a ∈ S

lemma good_append {S : Set F} {l l' : List (Gate F X)} (h : Good S l) (h' : Good S l') :
    Good S (l ++ l') := by
  intro a ha
  rcases List.mem_append.1 ha with h1 | h1
  · exact h a h1
  · exact h' a h1

lemma good_push {S : Set F} {l : List (Gate F X)} (h : Good S l) (g : Gate F X)
    (hg : ∀ a, g = Gate.const a → a ∈ S) : Good S (push l g).1 := by
  unfold push
  apply good_append h
  intro a ha
  simp only [List.mem_singleton] at ha
  exact hg a ha.symm

lemma good_sumOfProducts {S : Set F} (h0 : (0 : F) ∈ S) {l : List (Gate F X)} (h : Good S l)
    (ps : List (ℕ × ℕ)) : Good S (sumOfProducts l ps).1 := by
  cases ps with
  | nil => exact good_push h _ (by intro a ha; cases ha; exact h0)
  | cons p rest =>
    obtain ⟨i, j⟩ := p
    simp only [sumOfProducts]
    have hinit : Good S (push l (Gate.mul i j)).1 := good_push h _ (by intro a ha; cases ha)
    generalize push l (Gate.mul i j) = st at hinit
    induction rest generalizing st with
    | nil => exact hinit
    | cons pr rest ih =>
      simp only [List.foldl_cons]
      apply ih
      apply good_push _ _ (by intro a ha; cases ha)
      exact good_push hinit _ (by intro a ha; cases ha)

lemma good_block {S : Set F} {b : ℕ} {l : List (Gate F X)} (h : Good S l)
    (gadget : List (Gate F X) → State b → State b → List (Gate F X) × ℕ)
    (hg : ∀ acc p q, Good S acc → Good S (gadget acc p q).1) :
    Good S (block l gadget).1 := by
  unfold block
  generalize (fun _ _ => 0 : State b → State b → ℕ) = tab
  generalize entryList b = es
  induction es generalizing l tab with
  | nil => exact h
  | cons pq es ih =>
    simp only [List.foldl_cons]
    exact ih (hg _ _ _ h) _

lemma resetCoeff_mem (data : CofactorData F X) (t : Fin data.b) :
    data.resetCoeff t ∈ data.constSet := by
  unfold CofactorData.resetCoeff CofactorData.constSet
  by_cases ht : t.val < data.suffixCoeffs.length
  · rw [List.getD_eq_getElem _ _ ht]
    exact Or.inr ⟨t.val, ht, rfl⟩
  · rw [List.getD_eq_default _ _ (by omega)]
    left; simp

lemma eraseMatrix_mem (data : CofactorData F X) (x : X) (i j : Fin (data.b + 1)) :
    data.eraseMatrix x i j ∈ data.constSet := by
  classical
  have h0 : (0 : F) ∈ data.constSet := by left; simp
  have h1 : (1 : F) ∈ data.constSet := by left; simp
  unfold CofactorData.eraseMatrix
  simp only [Matrix.of_apply]
  by_cases hex : ∃ t : Fin data.b, t.castSucc = i
  · obtain ⟨t0, ht0⟩ := hex
    rw [Finset.sum_eq_single t0]
    · by_cases hA : t0.castSucc = i ∧ t0.succ = j ∧ data.letter t0 = x
      · rw [if_pos hA, if_neg]
        · simpa using h1
        · rintro ⟨_, hj, _⟩
          exact Fin.succ_ne_zero t0 (hA.2.1.trans hj.symm)
      · rw [if_neg hA, zero_add]
        split_ifs
        · exact resetCoeff_mem data t0
        · exact h0
    · intro t _ hne
      have : t.castSucc ≠ i := by
        intro h; apply hne; rw [← ht0] at h; exact Fin.castSucc_injective _ h
      rw [if_neg (fun h => this h.1), if_neg (fun h => this h.1), add_zero]
    · intro h; exact absurd (Finset.mem_univ t0) h
  · push Not at hex
    rw [Finset.sum_eq_zero]
    · exact h0
    · intro t _
      rw [if_neg (fun h => hex t h.1), if_neg (fun h => hex t h.1), add_zero]

lemma good_gateBlock (C : Circuit F X) (data : CofactorData F X)
    (tabs : List (State data.b → State data.b → ℕ)) (acc : List (Gate F X))
    (hacc : Good (C.consts ∪ data.constSet) acc) (g : Gate F X)
    (hg : ∀ a, g = Gate.const a → a ∈ C.consts) :
    Good (C.consts ∪ data.constSet) (gateBlock data tabs acc g).1 := by
  have h0 : (0 : F) ∈ C.consts ∪ data.constSet := Or.inr (by left; simp)
  cases g with
  | const a =>
    apply good_block hacc
    intro acc' p q hacc'
    apply good_push hacc'
    intro a' ha'
    cases ha'
    split_ifs
    · exact Or.inl (hg a rfl)
    · exact h0
  | var x =>
    apply good_block hacc
    intro acc' p q hacc'
    rcases p with _ | i <;> rcases q with _ | j
    · exact good_push hacc' _ (by intro a ha; cases ha)
    · exact good_push hacc' _ (by intro a ha; cases ha; exact Or.inr (eraseMatrix_mem _ _ _ _))
    · exact good_push hacc' _ (by intro a ha; cases ha; exact h0)
    · exact good_push hacc' _ (by intro a ha; cases ha; exact Or.inr (eraseMatrix_mem _ _ _ _))
  | add i j =>
    apply good_block hacc
    intro acc' p q hacc'
    exact good_push hacc' _ (by intro a ha; cases ha)
  | mul i j =>
    apply good_block hacc
    intro acc' p q hacc'
    exact good_sumOfProducts h0 hacc' _

lemma good_fold (C : Circuit F X) (data : CofactorData F X) (gs : List (Gate F X))
    (st : List (Gate F X) × List (State data.b → State data.b → ℕ))
    (hst : Good (C.consts ∪ data.constSet) st.1)
    (hsub : ∀ a, Gate.const a ∈ gs → a ∈ C.consts) :
    Good (C.consts ∪ data.constSet)
      (gs.foldl (fun st g => let r := gateBlock data st.2 st.1 g; (r.1, st.2 ++ [r.2])) st).1 := by
  induction gs generalizing st with
  | nil => exact hst
  | cons g gs ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact good_gateBlock C data _ _ hst g
        (by intro a ha; subst ha; exact hsub a List.mem_cons_self)
    · intro a ha; exact hsub a (List.mem_cons_of_mem _ ha)

lemma good_substGates (C : Circuit F X) (data : CofactorData F X) :
    Good (C.consts ∪ data.constSet) (substGates data C).1 :=
  good_fold C data C.gates ([], []) (by intro a ha; cases ha) (fun a h => h)

end NCFactorClosure607.Circuits.BAS

open NCFactorClosure607.Circuits.BAS in
theorem solution {F : Type*} [Field F] {X : Type*} (C : Circuit F X)
    (data : CofactorData F X) :
    (extractRight C data).consts ⊆ C.consts ∪ data.constSet := by
  have hc : data.c⁻¹ ∈ C.consts ∪ data.constSet := Or.inr (by left; simp)
  intro a ha
  change Gate.const a ∈ (extractRight C data).gates at ha
  unfold extractRight at ha
  split_ifs at ha with hb
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h
    · exact Or.inl h
    · cases h; exact hc
    · cases h
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h
    · exact good_substGates C data a h
    · cases h; exact hc
    · cases h
