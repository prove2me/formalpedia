-- Prove2me | solution 1 for CardinCollinsNagatsu2026.singleton_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:55:43.947073+00:00
-- url     : https://prove2.me/submissions/7a368f0e-2fac-448f-a705-26bbb5149a74

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026.Base

open CardinCollinsNagatsu2026 Finset

variable {N : ℕ}

lemma monomial_eq_ite (E : Finset (Fin N × Fin N)) (g : Equiv.Perm (Fin N)) :
    monomial E g = if (∀ e ∈ E, g e.1 = e.2) then 1 else 0 := by
  unfold monomial entry
  rw [Finset.prod_ite_zero]
  simp

/-- The number of permutations fixing a set `I` pointwise. -/
lemma card_fix (I : Finset (Fin N)) :
    (univ.filter (fun g : Equiv.Perm (Fin N) => ∀ i ∈ I, g i = i)).card =
      (N - I.card).factorial := by
  classical
  have h1 : Fintype.card {x : Fin N // x ∉ I} = N - I.card := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ I)]
    simp
  rw [← Fintype.card_subtype]
  have e1 : {g : Equiv.Perm (Fin N) // ∀ i ∈ I, g i = i} ≃
      {f : Equiv.Perm (Fin N) // ∀ a, ¬ (a ∉ I) → f a = a} :=
    Equiv.subtypeEquivRight (fun g => by simp)
  rw [Fintype.card_congr e1,
    Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm (fun x : Fin N => x ∉ I)).symm,
    Fintype.card_perm, h1]

lemma exists_perm_of_matching (E : Finset (Fin N × Fin N)) (hE : IsMatching E) :
    ∃ g : Equiv.Perm (Fin N), ∀ e ∈ E, g e.1 = e.2 := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a E ha ih =>
    have hE' : IsMatching E := fun e he e' he' h =>
      hE e (mem_insert_of_mem he) e' (mem_insert_of_mem he') h
    obtain ⟨g, hg⟩ := ih hE'
    refine ⟨Equiv.swap (g a.1) a.2 * g, ?_⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · simp
    · have hne : e ≠ a := fun h => ha (h ▸ he)
      have h1 : e.1 ≠ a.1 := fun h =>
        hne (hE e (mem_insert_of_mem he) a (mem_insert_self _ _) (Or.inl h))
      have h2 : e.2 ≠ a.2 := fun h =>
        hne (hE e (mem_insert_of_mem he) a (mem_insert_self _ _) (Or.inr h))
      rw [Equiv.Perm.mul_apply, hg e he]
      apply Equiv.swap_apply_of_ne_of_ne
      · rw [← hg e he]; exact fun h => h1 (g.injective h)
      · exact h2

lemma card_image_fst (E : Finset (Fin N × Fin N)) (hE : IsMatching E) :
    (E.image Prod.fst).card = E.card :=
  Finset.card_image_of_injOn (fun e he e' he' h => hE e he e' he' (Or.inl h))

lemma card_le_of_matching (E : Finset (Fin N × Fin N)) (hE : IsMatching E) : E.card ≤ N := by
  rw [← card_image_fst E hE]
  exact (Finset.card_le_univ _).trans (by simp)

lemma card_matching (E : Finset (Fin N × Fin N)) (hE : IsMatching E) :
    (univ.filter (fun g : Equiv.Perm (Fin N) => ∀ e ∈ E, g e.1 = e.2)).card =
      (N - E.card).factorial := by
  classical
  obtain ⟨g₀, hg₀⟩ := exists_perm_of_matching E hE
  rw [← card_image_fst E hE, ← card_fix (E.image Prod.fst)]
  apply Finset.card_bij (fun g _ => g₀⁻¹ * g)
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    rw [Equiv.Perm.mul_apply, hg e he, ← hg₀ e he]
    simp
  · intro g _ g' _ h
    exact mul_left_cancel h
  · intro h hh
    simp only [mem_filter, mem_univ, true_and] at hh
    refine ⟨g₀ * h, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and]
    intro e he
    rw [Equiv.Perm.mul_apply, hh e.1 (Finset.mem_image_of_mem _ he), hg₀ e he]

lemma filter_not_matching (E : Finset (Fin N × Fin N)) (hE : ¬ IsMatching E) :
    (univ.filter (fun g : Equiv.Perm (Fin N) => ∀ e ∈ E, g e.1 = e.2)) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro g _ hg
  apply hE
  intro e he e' he' h
  have h1 : e.1 = e'.1 := by
    rcases h with h | h
    · exact h
    · apply g.injective; rw [hg e he, hg e' he', h]
  have h2 : e.2 = e'.2 := by rw [← hg e he, ← hg e' he', h1]
  exact Prod.ext h1 h2

theorem permExp_monomial' (E : Finset (Fin N × Fin N)) :
    permExp N (monomial E) = matchProb N E := by
  classical
  unfold permExp matchProb
  have hsum : ∑ g : Equiv.Perm (Fin N), monomial E g =
      ((univ.filter (fun g : Equiv.Perm (Fin N) => ∀ e ∈ E, g e.1 = e.2)).card : ℝ) := by
    simp only [monomial_eq_ite]
    rw [Finset.sum_boole]
  rw [hsum]
  by_cases hE : IsMatching E
  · rw [if_pos hE, card_matching E hE]
    have hle : E.card ≤ N := card_le_of_matching E hE
    have hfac := Nat.factorial_mul_descFactorial hle
    rw [← hfac]
    push_cast
    have h1 : ((N - E.card).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (N.descFactorial E.card : ℝ) ≠ 0 := by
      have : N.descFactorial E.card ≠ 0 := by
        rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
      exact_mod_cast this
    field_simp
  · rw [if_neg hE, filter_not_matching E hE]
    simp

end CardinCollinsNagatsu2026.Base

namespace CardinCollinsNagatsu2026.Lin

open CardinCollinsNagatsu2026 CardinCollinsNagatsu2026.Base Finset

variable {N : ℕ}

lemma permExp_sum {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin N) → ℝ) :
    permExp N (fun g => ∑ i ∈ s, f i g) = ∑ i ∈ s, permExp N (f i) := by
  unfold permExp
  rw [Finset.sum_comm, Finset.sum_div]

lemma permExp_mul_const (f : Equiv.Perm (Fin N) → ℝ) (c : ℝ) :
    permExp N (fun g => f g * c) = permExp N f * c := by
  unfold permExp
  rw [← Finset.sum_mul]
  ring

lemma permExp_add (f h : Equiv.Perm (Fin N) → ℝ) :
    permExp N (fun g => f g + h g) = permExp N f + permExp N h := by
  unfold permExp
  rw [Finset.sum_add_distrib, add_div]

lemma permExp_sub (f h : Equiv.Perm (Fin N) → ℝ) :
    permExp N (fun g => f g - h g) = permExp N f - permExp N h := by
  unfold permExp
  rw [Finset.sum_sub_distrib, sub_div]

lemma permExp_const (c : ℝ) : permExp N (fun _ => c) = c := by
  unfold permExp
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have : (N.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma isMatching_singleton (e : Fin N × Fin N) : IsMatching ({e} : Finset (Fin N × Fin N)) := by
  intro a ha b hb _
  rw [Finset.mem_singleton] at ha hb
  rw [ha, hb]

lemma isMatching_subset {A B : Finset (Fin N × Fin N)} (h : A ⊆ B) (hB : IsMatching B) :
    IsMatching A := fun e he e' he' hh => hB e (h he) e' (h he') hh

lemma matchProb_of_matching {E : Finset (Fin N × Fin N)} (hE : IsMatching E) :
    matchProb N E = 1 / (N.descFactorial E.card : ℝ) := by
  unfold matchProb
  rw [if_pos hE]

lemma matchProb_of_not_matching {E : Finset (Fin N × Fin N)} (hE : ¬ IsMatching E) :
    matchProb N E = 0 := by
  unfold matchProb
  rw [if_neg hE]

lemma permExp_entry (e : Fin N × Fin N) : permExp N (entry e) = 1 / (N : ℝ) := by
  have h : entry e = monomial {e} := by
    funext g
    simp [monomial]
  rw [h, permExp_monomial', matchProb_of_matching (isMatching_singleton e)]
  simp

lemma prod_monomial {ι : Type*} (A : Finset ι) (E : ι → Finset (Fin N × Fin N))
    (g : Equiv.Perm (Fin N)) : ∏ t ∈ A, monomial (E t) g = monomial (A.biUnion E) g := by
  classical
  simp only [monomial_eq_ite]
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const_one]
  by_cases h : ∀ t ∈ A, ∀ e ∈ E t, g e.1 = e.2
  · rw [if_pos h, if_pos]
    intro e he
    obtain ⟨t, ht, he⟩ := Finset.mem_biUnion.mp he
    exact h t ht e he
  · rw [if_neg h, if_neg]
    intro h'
    exact h (fun t ht e he => h' e (Finset.mem_biUnion.mpr ⟨t, ht, he⟩))

lemma monomial_eq_prod (A : Finset (Fin N × Fin N)) (g : Equiv.Perm (Fin N)) :
    ∏ e ∈ A, entry e g = monomial A g := rfl

/-- Expansion of a product of centered entries. -/
lemma permExp_prod_centered (S : Finset (Fin N × Fin N)) :
    permExp N (fun g => ∏ e ∈ S, centered N (entry e) g) =
      ∑ A ∈ S.powerset, matchProb N A * (-1 / (N : ℝ)) ^ (S \ A).card := by
  have h1 : ∀ g, ∏ e ∈ S, centered N (entry e) g =
      ∑ A ∈ S.powerset, monomial A g * (-1 / (N : ℝ)) ^ (S \ A).card := by
    intro g
    simp only [centered, permExp_entry, sub_eq_add_neg]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_const, monomial_eq_prod]
    congr 2
    ring
  simp only [h1]
  rw [permExp_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [permExp_mul_const, permExp_monomial']

end CardinCollinsNagatsu2026.Lin

namespace CardinCollinsNagatsu2026.Thm

open CardinCollinsNagatsu2026 CardinCollinsNagatsu2026.Base CardinCollinsNagatsu2026.Lin Finset

theorem power_reduction' {N : ℕ} (_hN : 1 ≤ N) (e : Fin N × Fin N) (ℓ : ℕ)
    (g : Equiv.Perm (Fin N)) :
    (centered N (entry e) g) ^ ℓ = alphaCoef N ℓ * centered N (entry e) g + betaCoef N ℓ ∧
    (centered N (entry e) g) ^ ℓ = alphaCoef N ℓ * entry e g + (-1 / (N : ℝ)) ^ ℓ := by
  unfold centered
  rw [permExp_entry]
  unfold entry alphaCoef betaCoef
  split_ifs
  · constructor <;> ring
  · constructor
    · have : (0 - 1 / (N : ℝ)) = -1 / (N : ℝ) := by ring
      rw [this]; ring
    · have : (0 - 1 / (N : ℝ)) = -1 / (N : ℝ) := by ring
      rw [this]; ring

theorem two_blocks' {N : ℕ} (E1 E2 : Finset (Fin N × Fin N)) :
    permExp N (fun g => centered N (monomial E1) g * centered N (monomial E2) g) =
      matchProb N (E1 ∪ E2) - matchProb N E1 * matchProb N E2 := by
  classical
  have hmul : ∀ g, monomial E1 g * monomial E2 g = monomial (E1 ∪ E2) g := by
    intro g
    have := prod_monomial (N := N) ({true, false} : Finset Bool)
      (fun b => if b then E1 else E2) g
    rw [Finset.prod_pair (by decide)] at this
    simp only [if_true, Bool.false_eq_true, if_false] at this
    rw [this]
    congr 1
    ext e
    simp
  have h1 : ∀ g, centered N (monomial E1) g * centered N (monomial E2) g =
      monomial (E1 ∪ E2) g - monomial E1 g * matchProb N E2 - monomial E2 g * matchProb N E1 +
        matchProb N E1 * matchProb N E2 := by
    intro g
    simp only [centered, permExp_monomial']
    rw [← hmul]
    ring
  simp only [h1]
  rw [permExp_add, permExp_sub, permExp_sub, permExp_mul_const, permExp_mul_const, permExp_const,
    permExp_monomial', permExp_monomial', permExp_monomial']
  ring

theorem prop_2_1' {N T : ℕ} (E : Fin T → Finset (Fin N × Fin N)) :
    permExp N (fun g => ∏ t, centered N (monomial (E t)) g) =
      ∑ A ∈ (univ : Finset (Fin T)).powerset,
        (-1 : ℝ) ^ (T - A.card) * matchProb N (A.biUnion E) *
          ∏ t ∈ univ \ A, matchProb N (E t) := by
  classical
  have h1 : ∀ g, ∏ t, centered N (monomial (E t)) g =
      ∑ A ∈ (univ : Finset (Fin T)).powerset, monomial (A.biUnion E) g *
        ((-1 : ℝ) ^ (T - A.card) * ∏ t ∈ univ \ A, matchProb N (E t)) := by
    intro g
    simp only [centered, permExp_monomial', sub_eq_add_neg]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [prod_monomial, Finset.prod_neg, Finset.card_univ_diff, Fintype.card_fin]
  simp only [h1]
  rw [permExp_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [permExp_mul_const, permExp_monomial']
  ring

theorem disjoint_blocks_eq_H' {N T : ℕ} (E : Fin T → Finset (Fin N × Fin N))
    (hm : ∀ t, IsMatching (E t))
    (hd : ∀ t t', t ≠ t' → ∀ e ∈ E t, ∀ e' ∈ E t', e.1 ≠ e'.1 ∧ e.2 ≠ e'.2) :
    permExp N (fun g => ∏ t, centered N (monomial (E t)) g) =
      Hfun N 0 (fun t => (E t).card) := by
  classical
  rw [prop_2_1']
  unfold Hfun
  refine Finset.sum_congr rfl fun A _ => ?_
  have hU : IsMatching (A.biUnion E) := by
    intro e he e' he' h
    obtain ⟨t, -, het⟩ := Finset.mem_biUnion.mp he
    obtain ⟨t', -, het'⟩ := Finset.mem_biUnion.mp he'
    by_cases htt : t = t'
    · subst htt; exact hm t e het e' het' h
    · have := hd t t' htt e het e' het'
      rcases h with h | h
      · exact absurd h this.1
      · exact absurd h this.2
  have hcard : (A.biUnion E).card = ∑ t ∈ A, (E t).card := by
    apply Finset.card_biUnion
    intro t _ t' _ htt
    show Disjoint (E t) (E t')
    rw [Finset.disjoint_left]
    intro e he he'
    exact (hd t t' htt e he e he').1 rfl
  rw [matchProb_of_matching hU, hcard, zero_add]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [matchProb_of_matching (hm t)]

theorem matching_singletons' {N : ℕ} (S : Finset (Fin N × Fin N)) (hS : IsMatching S) :
    permExp N (fun g => ∏ e ∈ S, centered N (entry e) g) =
      ∑ j ∈ Finset.range (S.card + 1), (S.card.choose j : ℝ) *
        (-1 / (N : ℝ)) ^ (S.card - j) / (N.descFactorial j : ℝ) := by
  classical
  rw [permExp_prod_centered]
  have h1 : ∀ A ∈ S.powerset, matchProb N A * (-1 / (N : ℝ)) ^ (S \ A).card =
      (fun j : ℕ => (-1 / (N : ℝ)) ^ (S.card - j) / (N.descFactorial j : ℝ)) A.card := by
    intro A hA
    have hAS : A ⊆ S := Finset.mem_powerset.mp hA
    rw [matchProb_of_matching (isMatching_subset hAS hS), Finset.card_sdiff_of_subset hAS]
    ring
  rw [Finset.sum_congr rfl h1]
  refine (Finset.sum_powerset_apply_card
    (fun j : ℕ => (-1 / (N : ℝ)) ^ (S.card - j) / (N.descFactorial j : ℝ))).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul]
  ring

end CardinCollinsNagatsu2026.Thm

namespace CardinCollinsNagatsu2026.Thm

open CardinCollinsNagatsu2026 CardinCollinsNagatsu2026.Base CardinCollinsNagatsu2026.Lin Finset

lemma card_filter_lt {N k : ℕ} (hk : k ≤ N) :
    (univ.filter (fun i : Fin N => (i : ℕ) < k)).card = k := by
  have : (univ.filter (fun i : Fin N => (i : ℕ) < k)) =
      (univ : Finset (Fin k)).map (Fin.castLEEmb hk) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro h; exact ⟨⟨i, h⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩; exact j.2
  rw [this, card_map, card_univ, Fintype.card_fin]

def diagSet (N k : ℕ) : Finset (Fin N × Fin N) :=
  (univ.filter (fun i : Fin N => (i : ℕ) < k)).image (fun i => (i, i))

lemma diagSet_matching (N k : ℕ) : IsMatching (diagSet N k) := by
  intro e he e' he' h
  simp only [diagSet, mem_image, mem_filter, mem_univ, true_and] at he he'
  obtain ⟨i, -, rfl⟩ := he
  obtain ⟨i', -, rfl⟩ := he'
  rcases h with h | h <;> simp only at h <;> rw [h]

lemma diagSet_card {N k : ℕ} (hk : k ≤ N) : (diagSet N k).card = k := by
  rw [diagSet, Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).1),
    card_filter_lt hk]

lemma diagMoment_eq (N k : ℕ) :
    diagMoment N k = permExp N (fun g => ∏ e ∈ diagSet N k, centered N (entry e) g) := by
  unfold diagMoment diagSet
  congr 1
  funext g
  rw [Finset.prod_image]
  intro a _ b _ h
  exact (Prod.ext_iff.mp h).1

theorem singleton_binomial' (N k : ℕ) (hk : k ≤ N) :
    diagMoment N k = ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (-1 / (N : ℝ)) ^ (k - j) /
      (N.descFactorial j : ℝ) := by
  rw [diagMoment_eq, matching_singletons' _ (diagSet_matching N k), diagSet_card hk]

noncomputable def tseq (N : ℕ) (j : ℕ) : ℝ := (N : ℝ) ^ j / (N.descFactorial j : ℝ)

lemma tseq_rel {N j : ℕ} (hj : j < N) : ((N : ℝ) - j) * tseq N (j + 1) = N * tseq N j := by
  unfold tseq
  have h1 : (N.descFactorial (j + 1) : ℝ) = ((N : ℝ) - j) * (N.descFactorial j : ℝ) := by
    rw [Nat.descFactorial_succ]; push_cast [Nat.cast_sub hj.le]; ring
  have h2 : (N.descFactorial j : ℝ) ≠ 0 := by
    have : N.descFactorial j ≠ 0 := by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    exact_mod_cast this
  have h3 : (N : ℝ) - j ≠ 0 := by
    have : (j : ℝ) < N := by exact_mod_cast hj
    linarith
  rw [h1, pow_succ]
  field_simp

noncomputable def fd (t : ℕ → ℝ) (k : ℕ) : ℕ → ℝ := (fwdDiff 1)^[k] t

lemma fd_zero (t : ℕ → ℝ) (j : ℕ) : fd t 0 j = t j := rfl

lemma fd_succ (t : ℕ → ℝ) (k j : ℕ) : fd t (k + 1) j = fd t k (j + 1) - fd t k j := by
  unfold fd
  rw [Function.iterate_succ_apply']
  rfl

lemma fd_rel0 {N j : ℕ} (hj : j < N) :
    ((N : ℝ) - j) * fd (tseq N) 1 j = j * fd (tseq N) 0 j := by
  have e := fd_succ (tseq N) 0 j
  rw [fd_zero, fd_zero] at e
  rw [e, fd_zero]
  linear_combination tseq_rel hj

lemma fd_rel {N : ℕ} (k : ℕ) : ∀ j : ℕ, j + k + 1 < N →
    ((N : ℝ) - j) * fd (tseq N) (k + 2) j =
      ((k : ℝ) + 1) * fd (tseq N) (k + 1) (j + 1) + j * fd (tseq N) (k + 1) j +
        ((k : ℝ) + 1) * fd (tseq N) k (j + 1) := by
  induction k with
  | zero =>
    intro j hj
    have A := fd_rel0 (N := N) (j := j + 1) (by omega)
    have B := fd_rel0 (N := N) (j := j) (by omega)
    have e1 := fd_succ (tseq N) 1 j
    have e3 := fd_succ (tseq N) 0 j
    push_cast at A ⊢
    linear_combination ((N : ℝ) - j) * e1 + A - B - (j : ℝ) * e3
  | succ k ih =>
    intro j hj
    have A := ih (j + 1) (by omega)
    have B := ih j (by omega)
    have e1 := fd_succ (tseq N) (k + 2) j
    have e2 := fd_succ (tseq N) (k + 1) (j + 1)
    have e3 := fd_succ (tseq N) (k + 1) j
    have e4 := fd_succ (tseq N) k (j + 1)
    push_cast at A ⊢
    linear_combination ((N : ℝ) - j) * e1 + A - B - ((k : ℝ) + 1) * e2 - (j : ℝ) * e3 -
      ((k : ℝ) + 1) * e4

lemma fd_rec {N m : ℕ} (hm : m + 2 ≤ N) :
    ((N : ℝ) - (m + 1)) * fd (tseq N) (m + 2) 0 =
      2 * ((m : ℝ) + 1) * fd (tseq N) (m + 1) 0 + ((m : ℝ) + 1) * fd (tseq N) m 0 := by
  have R := fd_rel (N := N) m 0 (by omega)
  have e1 := fd_succ (tseq N) (m + 1) 0
  have e2 := fd_succ (tseq N) m 0
  push_cast at R
  linear_combination R - ((m : ℝ) + 1) * e1 - ((m : ℝ) + 1) * e2

lemma diag_eq_fd {N k : ℕ} (hk : k ≤ N) (hN : 1 ≤ N) :
    diagMoment N k = fd (tseq N) k 0 / (N : ℝ) ^ k := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [singleton_binomial' N k hk]
  unfold fd
  rw [fwdDiff_iter_eq_sum_shift, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
  have e : (-1 / (N : ℝ)) ^ (k - j) = (-1 : ℝ) ^ (k - j) * (N : ℝ) ^ j / (N : ℝ) ^ k := by
    rw [div_pow, div_eq_div_iff (pow_ne_zero _ hN0) (pow_ne_zero _ hN0), mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hjk]
  rw [e]
  simp only [zsmul_eq_mul, zero_add, smul_eq_mul, mul_one]
  unfold tseq
  push_cast
  ring

end CardinCollinsNagatsu2026.Thm

namespace CardinCollinsNagatsu2026.Thm

open CardinCollinsNagatsu2026 CardinCollinsNagatsu2026.Base CardinCollinsNagatsu2026.Lin Finset
open scoped Nat

/-- `D_k = Δ^k t (0)`, so that `a_k(N) = D_k / N^k`. -/
noncomputable def Dk (N k : ℕ) : ℝ := fd (tseq N) k 0

lemma Dk_zero (N : ℕ) : Dk N 0 = 1 := by simp [Dk, fd_zero, tseq]

lemma Dk_one {N : ℕ} (hN : 1 ≤ N) : Dk N 1 = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  unfold Dk
  rw [fd_succ, fd_zero, fd_zero]
  simp [tseq, hN0]

lemma Dk_rec {N m : ℕ} (hm : m + 2 ≤ N) :
    ((N : ℝ) - (m + 1)) * Dk N (m + 2) = ((m : ℝ) + 1) * (2 * Dk N (m + 1) + Dk N m) := by
  have := fd_rec (N := N) (m := m) hm
  unfold Dk
  linarith

/-- Normalised even terms `D_{2r} N^r / (2r-1)!!`. -/
noncomputable def Ev (N r : ℕ) : ℝ := Dk N (2 * r) * (N : ℝ) ^ r / ((2 * r - 1)‼ : ℝ)

/-- Normalised odd terms `D_{2r+1} N^{r+1} / (2r+1)!!`. -/
noncomputable def Od (N r : ℕ) : ℝ := Dk N (2 * r + 1) * (N : ℝ) ^ (r + 1) / ((2 * r + 1)‼ : ℝ)

lemma df_step (r : ℕ) : ((2 * r + 1)‼ : ℝ) = (2 * (r : ℝ) + 1) * ((2 * r - 1)‼ : ℝ) := by
  rcases r with _ | r
  · simp
  · rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 from by ring, Nat.doubleFactorial_add_two,
      show 2 * (r + 1) - 1 = 2 * r + 1 from by omega]
    push_cast
    ring

lemma df_step2 (r : ℕ) : ((2 * (r + 1) + 1)‼ : ℝ) = (2 * (r : ℝ) + 3) * ((2 * r + 1)‼ : ℝ) := by
  rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 from by ring, Nat.doubleFactorial_add_two]
  push_cast
  ring

lemma df_ne (n : ℕ) : ((n‼ : ℕ) : ℝ) ≠ 0 := by
  have := Nat.doubleFactorial_pos n
  positivity

lemma Ev_rec {N r : ℕ} (h : 2 * r + 2 ≤ N) :
    ((N : ℝ) - (2 * r + 1)) * Ev N (r + 1) = N * Ev N r + 2 * (2 * r + 1) * Od N r := by
  have R := Dk_rec (N := N) (m := 2 * r) h
  have hN0 : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  have hlt : (2 * (r : ℝ) + 2) ≤ N := by exact_mod_cast h
  have hD : (N : ℝ) - (2 * r + 1) ≠ 0 := by linarith
  have h2r : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  have hdf := df_ne (2 * r - 1)
  push_cast at R
  have hx : Dk N (2 * r + 2) =
      (2 * (r : ℝ) + 1) * (2 * Dk N (2 * r + 1) + Dk N (2 * r)) / ((N : ℝ) - (2 * r + 1)) := by
    rw [eq_div_iff hD]; linear_combination R
  unfold Ev Od
  rw [show 2 * (r + 1) = 2 * r + 2 from by ring, show 2 * r + 2 - 1 = 2 * r + 1 from rfl,
    df_step r, hx]
  field_simp
  ring

lemma Od_rec {N r : ℕ} (h : 2 * r + 3 ≤ N) :
    (2 * (r : ℝ) + 3) * ((N : ℝ) - (2 * r + 2)) * Od N (r + 1) =
      (2 * r + 2) * N * (2 * Ev N (r + 1) + Od N r) := by
  have R := Dk_rec (N := N) (m := 2 * r + 1) h
  have hN0 : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  have hlt : (2 * (r : ℝ) + 3) ≤ N := by exact_mod_cast h
  have hD : (N : ℝ) - (2 * r + 2) ≠ 0 := by linarith
  have h2r : (2 * (r : ℝ) + 3) ≠ 0 := by positivity
  have h2r' : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  have hdf := df_ne (2 * r + 1)
  push_cast at R
  have hx : Dk N (2 * r + 3) =
      (2 * (r : ℝ) + 2) * (2 * Dk N (2 * r + 2) + Dk N (2 * r + 1)) / ((N : ℝ) - (2 * r + 2)) := by
    rw [eq_div_iff hD]; linear_combination R
  unfold Ev Od
  rw [show 2 * (r + 1) + 1 = 2 * r + 3 from by ring, show 2 * (r + 1) = 2 * r + 2 from by ring,
    show 2 * r + 2 - 1 = 2 * r + 1 from rfl, hx,
    show ((2 * r + 3)‼ : ℝ) = (2 * (r : ℝ) + 3) * ((2 * r + 1)‼ : ℝ) from df_step2 r]
  have hD' : (N : ℝ) - 2 * ((r : ℝ) + 1) ≠ 0 := by
    intro h0; apply hD; linarith
  field_simp
  ring

/-- The first-order coefficient for even indices, in terms of `r = k/2`. -/
noncomputable def pe (r : ℝ) : ℝ := 16 / 9 * r ^ 3 - r ^ 2 / 3 - 4 / 9 * r

lemma pe_nonneg {r : ℝ} (hr : 1 ≤ r) : 0 ≤ pe r := by
  unfold pe
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr)) (sub_nonneg.mpr hr)]

lemma Ev_Od_bound {N : ℕ} (hN : 1 ≤ N) : ∀ r : ℕ,
    (2 * r ≤ N → 1 + pe r / N ≤ Ev N r) ∧
    (2 * r + 1 ≤ N →
      4 * (r : ℝ) / 3 * (1 + 2 / 27 * (2 * (r : ℝ) + 1) ^ 3 / N) ≤ Od N r) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  intro r
  induction r with
  | zero =>
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · simp [Ev, pe, Dk_zero]
    · simp [Od, Dk_one hN]
  | succ r ih =>
    obtain ⟨ihE, ihO⟩ := ih
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hE' : 2 * (r + 1) ≤ N → 1 + pe ((r : ℝ) + 1) / N ≤ Ev N (r + 1) := by
      intro h
      have hlt : (2 * (r : ℝ) + 2) ≤ N := by exact_mod_cast h
      have e := Ev_rec (N := N) (r := r) (by omega)
      have hE := ihE (by omega)
      have hO := ihO (by omega)
      have hO' : 4 * (r : ℝ) / 3 ≤ Od N r := by
        refine le_trans ?_ hO
        have h0 : 0 ≤ 2 / 27 * (2 * (r : ℝ) + 1) ^ 3 / N := by positivity
        nlinarith [mul_nonneg hr0 h0]
      have hNq : (N : ℝ) * (pe ((r : ℝ) + 1) / N) = pe ((r : ℝ) + 1) := by field_simp
      have hNp : (N : ℝ) * (pe r / N) = pe r := by field_simp
      have hq : 0 ≤ pe ((r : ℝ) + 1) / N := div_nonneg (pe_nonneg (by linarith)) hN0.le
      have hpos : 0 < (N : ℝ) - (2 * r + 1) := by linarith
      refine le_of_mul_le_mul_left ?_ hpos
      rw [e]
      have hd : pe ((r : ℝ) + 1) - pe r = (2 * r + 1) * (8 * r + 3) / 3 := by unfold pe; ring
      generalize pe ((r : ℝ) + 1) / N = q at hNq hq ⊢
      have h1 : (N : ℝ) + pe r ≤ N * Ev N r := by
        have := mul_le_mul_of_nonneg_left hE hN0.le
        rw [mul_add, hNp, mul_one] at this
        exact this
      have h2 : 2 * (2 * (r : ℝ) + 1) * (4 * (r : ℝ) / 3) ≤ 2 * (2 * (r : ℝ) + 1) * Od N r :=
        mul_le_mul_of_nonneg_left hO' (by positivity)
      have h3 : ((N : ℝ) - (2 * r + 1)) * (1 + q) =
          N + pe ((r : ℝ) + 1) - (2 * r + 1) - (2 * r + 1) * q := by
        linear_combination hNq
      have h4 : 0 ≤ (2 * (r : ℝ) + 1) * q := by positivity
      rw [h3]
      nlinarith
    refine ⟨by exact_mod_cast hE', fun h => ?_⟩
    have hlt : (2 * (r : ℝ) + 3) ≤ N := by exact_mod_cast (by omega : 2 * r + 3 ≤ N)
    have e := Od_rec (N := N) (r := r) (by omega)
    have hE := hE' (by omega)
    have hO := ihO (by omega)
    push_cast
    have hc0 : 0 ≤ 2 / 27 * (2 * ((r : ℝ) + 1) + 1) ^ 3 / N := by positivity
    have hNc : (N : ℝ) * (2 / 27 * (2 * ((r : ℝ) + 1) + 1) ^ 3 / N) =
        2 / 27 * (2 * ((r : ℝ) + 1) + 1) ^ 3 := by field_simp
    have hNd : (N : ℝ) * (2 / 27 * (2 * (r : ℝ) + 1) ^ 3 / N) =
        2 / 27 * (2 * (r : ℝ) + 1) ^ 3 := by field_simp
    have hNq : (N : ℝ) * (pe ((r : ℝ) + 1) / N) = pe ((r : ℝ) + 1) := by field_simp
    have h1 : (N : ℝ) + pe ((r : ℝ) + 1) ≤ N * Ev N (r + 1) := by
      have := mul_le_mul_of_nonneg_left hE hN0.le
      rw [mul_add, hNq, mul_one] at this
      exact this
    have h2 : 4 * (r : ℝ) / 3 * (N + 2 / 27 * (2 * (r : ℝ) + 1) ^ 3) ≤ N * Od N r := by
      have := mul_le_mul_of_nonneg_left hO hN0.le
      have e2 : (N : ℝ) * (4 * (r : ℝ) / 3 * (1 + 2 / 27 * (2 * (r : ℝ) + 1) ^ 3 / N)) =
          4 * (r : ℝ) / 3 * (N + 2 / 27 * (2 * (r : ℝ) + 1) ^ 3) := by
        linear_combination (4 * (r : ℝ) / 3) * hNd
      rw [e2] at this
      exact this
    generalize 2 / 27 * (2 * ((r : ℝ) + 1) + 1) ^ 3 / (N : ℝ) = c at hc0 hNc ⊢
    have hpos : 0 < (2 * (r : ℝ) + 3) * ((N : ℝ) - (2 * r + 2)) := by
      apply mul_pos (by positivity); linarith
    refine le_of_mul_le_mul_left ?_ hpos
    rw [e]
    have h3 : (2 * (r : ℝ) + 2) * N * (2 * Ev N (r + 1) + Od N r) =
        (2 * (r : ℝ) + 2) * (2 * (N * Ev N (r + 1)) + N * Od N r) := by ring
    have h4 : (2 * (r : ℝ) + 3) * ((N : ℝ) - (2 * r + 2)) * (4 * ((r : ℝ) + 1) / 3 * (1 + c)) =
        (2 * (r : ℝ) + 3) * (4 * ((r : ℝ) + 1) / 3) *
          (N + 2 / 27 * (2 * ((r : ℝ) + 1) + 1) ^ 3 - (2 * r + 2) - (2 * r + 2) * c) := by
      linear_combination ((2 * (r : ℝ) + 3) * (4 * ((r : ℝ) + 1) / 3)) * hNc
    rw [h3, h4]
    have h5 : (2 * (r : ℝ) + 2) * (2 * (N + pe ((r : ℝ) + 1)) +
          4 * (r : ℝ) / 3 * (N + 2 / 27 * (2 * (r : ℝ) + 1) ^ 3)) ≤
        (2 * (r : ℝ) + 2) * (2 * (N * Ev N (r + 1)) + N * Od N r) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 : (2 * (r : ℝ) + 3) * (4 * ((r : ℝ) + 1) / 3) *
          (N + 2 / 27 * (2 * ((r : ℝ) + 1) + 1) ^ 3 - (2 * r + 2) - (2 * r + 2) * c) ≤
        (2 * (r : ℝ) + 3) * (4 * ((r : ℝ) + 1) / 3) *
          (N + 2 / 27 * (2 * ((r : ℝ) + 1) + 1) ^ 3 - (2 * r + 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : 0 ≤ (2 * (r : ℝ) + 2) * c := by positivity
      linarith
    refine le_trans h6 (le_trans ?_ h5)
    have key : (2 * (r : ℝ) + 2) * (2 * (N + pe ((r : ℝ) + 1)) +
          4 * (r : ℝ) / 3 * (N + 2 / 27 * (2 * (r : ℝ) + 1) ^ 3)) -
        (2 * (r : ℝ) + 3) * (4 * ((r : ℝ) + 1) / 3) *
          (N + 2 / 27 * (2 * ((r : ℝ) + 1) + 1) ^ 3 - (2 * r + 2)) =
        (2 * (r : ℝ) + 2) * (2 / 3) * (105 * (r : ℝ) ^ 2 + 184 * r + 81) / 27 := by
      unfold pe; ring
    have : 0 ≤ (2 * (r : ℝ) + 2) * (2 / 3) * (105 * (r : ℝ) ^ 2 + 184 * r + 81) / 27 := by
      positivity
    linarith

theorem singleton_sharp' (N k : ℕ) (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    2 * (k : ℝ) ^ 3 / (27 * N) ≤ diagMoment N k / aTilde N k - 1 := by
  have hN : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hN0.ne'
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
  · have hr : 1 ≤ r := by omega
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hb := (Ev_Od_bound hN r).1 hkN
    have hratio : diagMoment N (2 * r) / aTilde N (2 * r) = Ev N r := by
      rw [diag_eq_fd hkN hN]
      unfold aTilde Ev Dk
      rw [if_pos (even_two_mul r), Nat.mul_div_cancel_left r two_pos,
        show 3 * r = 2 * r + r from by ring, pow_add]
      have hdf := df_ne (2 * r - 1)
      field_simp
    rw [hratio]
    have h1 : 2 * ((2 * r : ℕ) : ℝ) ^ 3 / (27 * N) ≤ pe r / N := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) hN0]
      have : 2 * (2 * (r : ℝ)) ^ 3 ≤ 27 * pe r := by
        unfold pe
        nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hr'),
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hr')) (sub_nonneg.mpr hr')]
      nlinarith
    linarith
  · have hr : 1 ≤ r := by omega
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hb := (Ev_Od_bound hN r).2 hkN
    have hratio : diagMoment N (2 * r + 1) / aTilde N (2 * r + 1) =
        Od N r / (4 * (r : ℝ) / 3) := by
      rw [diag_eq_fd hkN hN]
      unfold aTilde Od Dk
      rw [if_neg (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one r)),
        show (2 * r + 1) / 2 = r from by omega,
        show 3 * r + 2 = (2 * r + 1) + (r + 1) from by ring, pow_add (N : ℝ) (2 * r + 1) (r + 1)]
      have hdf := df_ne (2 * r + 1)
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hratio, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) hb
    push_cast
    field_simp
    ring

end CardinCollinsNagatsu2026.Thm

open CardinCollinsNagatsu2026
open Finset

theorem solution (N k : ℕ) (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    2 * (k : ℝ) ^ 3 / (27 * N) ≤ diagMoment N k / aTilde N k - 1 :=
  Thm.singleton_sharp' N k hk2 hkN
