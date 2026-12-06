-- Prove2me | solution 1 for ssc_container_cover
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:23.819083+00:00
-- url     : https://prove2.me/submissions/e70bfcf3-13a5-4395-94e5-c3c2f0bdcaad

import Definitions.hex_9e.hex_cb.Def_SscFamilies
import Mathlib.Data.Real.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

private theorem infrequent {n ell : ℕ} (A : Finset (Fin n)) (B : Ssc.Family n)
    (d : ℝ) (hd : 0 < d) (hA : (ell : ℝ) * d < A.card)
    (hB : B.Nonempty) (hsize : ∀ T ∈ B, T.card ≤ ell) :
    ∃ v ∈ A, ((B.filter fun T => v ∈ T).card : ℝ) * d < B.card := by
  classical
  by_contra! hall
  have lower (v : Fin n) (hv : v ∈ A) :
      (B.card : ℝ) / d ≤ ((B.bipartiteAbove (fun a T => a ∈ T) v).card : ℝ) :=
    (div_le_iff₀ hd).2 (hall v hv)
  have upper (T : Finset (Fin n)) (hT : T ∈ B) :
      ((A.bipartiteBelow (fun a T => a ∈ T) T).card : ℝ) ≤ ell := by
    exact_mod_cast (Finset.card_le_card (show A.bipartiteBelow (fun a T => a ∈ T) T ⊆ T from
      fun x hx => (Finset.mem_filter.mp hx).2)).trans (hsize T hT)
  have count := Finset.card_nsmul_le_card_nsmul (fun (a : Fin n) (T : Finset (Fin n)) => a ∈ T) lower upper
  simp only [nsmul_eq_mul] at count
  rw [← mul_div_assoc, div_le_iff₀ hd] at count
  have positive : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  nlinarith [mul_lt_mul_of_pos_right hA positive]

/-- Branch on a least-frequent (or any sufficiently infrequent) element.
The live witnesses partition at each branch, so they also bound the number of leaves. -/
private theorem coverBranches {n ell : ℕ} (d : ℝ) (hd : 1 ≤ d)
    (fuel : ℕ) (F A : Finset (Fin n)) (D B : Ssc.Family n)
    (hFuel : A.card ≤ fuel) (hF : F.card ≤ ell)
    (window : ∀ S ∈ D, F ⊆ S ∧ S ⊆ F ∪ A)
    (witness : ∀ S ∈ D, ∀ T, F ⊆ T → T ⊆ S → T.card ≤ ell → T ∈ B)
    (hSmall : ∀ T ∈ B, T.card ≤ ell)
    (budget : (B.card : ℝ) * d ^ F.card < d ^ ell) :
    ∃ K : Ssc.Family n, K.card ≤ B.card ∧
      (∀ C ∈ K, (C.card : ℝ) < 2 * ell * d) ∧
      ∀ S ∈ D, ∃ C ∈ K, S ⊆ C := by
  classical
  induction fuel using Nat.strong_induction_on generalizing F A D B with
  | h fuel ih =>
    by_cases empty : D = ∅
    · exact ⟨∅, by simp, by simp, by simp [empty]⟩
    obtain ⟨S, hS⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have hLive : F ∈ B := witness S hS F (by rfl) (window S hS).1 hF
    have nonempty : B.Nonempty := ⟨F, hLive⟩
    have hdpos : 0 < d := lt_of_lt_of_le zero_lt_one hd
    have hStrict : F.card < ell := by
      by_contra! h
      have heq : F.card = ell := Nat.le_antisymm hF h
      have one : (1 : ℝ) ≤ B.card := by exact_mod_cast nonempty.card_pos
      rw [heq] at budget
      linarith [mul_le_mul_of_nonneg_right one (pow_nonneg hdpos.le ell)]
    by_cases stop : (A.card : ℝ) ≤ ell * d
    · refine ⟨{F ∪ A}, by simpa using nonempty.card_pos, ?_, ?_⟩
      · intro C hC
        obtain rfl := Finset.mem_singleton.mp hC
        have hc : ((F ∪ A).card : ℝ) ≤ F.card + (A.card : ℝ) := by
          exact_mod_cast Finset.card_union_le F A
        have hf' : (F.card : ℝ) < ell := by exact_mod_cast hStrict
        have he : (0 : ℝ) ≤ ell := by positivity
        nlinarith [mul_nonneg he (sub_nonneg.mpr hd)]
      · exact fun T hT => ⟨_, Finset.mem_singleton_self _, (window T hT).2⟩
    obtain ⟨v, hv, hvSmall⟩ := infrequent A B d hdpos (lt_of_not_ge stop) nonempty hSmall
    let A' := A.erase v
    have less : A'.card < fuel := lt_of_lt_of_le (Finset.card_erase_lt_of_mem hv) hFuel
    let yesD := D.filter (fun T => v ∈ T)
    let noD := D.filter (fun T => v ∉ T)
    let yesB := B.filter (fun T => v ∈ T)
    let noB := B.filter (fun T => v ∉ T)
    have winNo : ∀ T ∈ noD, F ⊆ T ∧ T ⊆ F ∪ A' := by
      intro T ht
      obtain ⟨hT, hvT⟩ := Finset.mem_filter.mp ht
      refine ⟨(window T hT).1, fun x hx => ?_⟩
      rcases Finset.mem_union.mp ((window T hT).2 hx) with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun eq => hvT (eq ▸ hx), h⟩)
    have winYes : ∀ T ∈ yesD, insert v F ⊆ T ∧ T ⊆ insert v F ∪ A' := by
      intro T ht
      obtain ⟨hT, hvT⟩ := Finset.mem_filter.mp ht
      refine ⟨Finset.insert_subset hvT (window T hT).1, fun x hx => ?_⟩
      by_cases heq : x = v
      · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl heq))
      · rcases Finset.mem_union.mp ((window T hT).2 hx) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨heq, h⟩)
    have noBudget : (noB.card : ℝ) * d ^ F.card < d ^ ell := by
      have hc : (noB.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_filter_le _ _
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (pow_nonneg hdpos.le _)) budget
    obtain ⟨L, hL, sizeL, coversL⟩ := ih _ less F A' noD noB (by rfl) hF winNo
      (fun T ht X hFX hXT hcard =>
        Finset.mem_filter.mpr ⟨witness _ (Finset.mem_filter.mp ht).1 _ hFX hXT hcard,
          fun hvX => (Finset.mem_filter.mp ht).2 (hXT hvX)⟩)
      (fun T ht => hSmall T (Finset.mem_filter.mp ht).1) noBudget
    have hcIns := Finset.card_insert_le v F
    have yesBudget : (yesB.card : ℝ) * d ^ (insert v F).card < d ^ ell := by
      calc
        _ ≤ (yesB.card : ℝ) * d ^ (F.card + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd hcIns) (by positivity)
        _ = ((yesB.card : ℝ) * d) * d ^ F.card := by rw [pow_succ]; ac_rfl
        _ ≤ (B.card : ℝ) * d ^ F.card :=
          mul_le_mul_of_nonneg_right hvSmall.le (pow_nonneg hdpos.le _)
        _ < d ^ ell := budget
    obtain ⟨R, hR, sizeR, coversR⟩ := ih _ less (insert v F) A' yesD yesB (by rfl)
      (by omega) winYes
      (fun T ht X hFX hXT hcard =>
        Finset.mem_filter.mpr ⟨witness _ (Finset.mem_filter.mp ht).1 _
          ((Finset.subset_insert _ _).trans hFX) hXT hcard, hFX (Finset.mem_insert_self _ _)⟩)
      (fun T ht => hSmall T (Finset.mem_filter.mp ht).1) yesBudget
    refine ⟨L ∪ R, ?_, ?_, ?_⟩
    · have hparts : yesB.card + noB.card = B.card := Finset.card_filter_add_card_filter_not (fun T => v ∈ T)
      have := Finset.card_union_le L R
      omega
    · intro C hC
      exact (Finset.mem_union.mp hC).elim (sizeL C) (sizeR C)
    · intro T hT
      by_cases h : v ∈ T
      · obtain ⟨C, hc, htc⟩ := coversR T (Finset.mem_filter.mpr ⟨hT, h⟩)
        exact ⟨C, Finset.mem_union_right _ hc, htc⟩
      · obtain ⟨C, hc, htc⟩ := coversL T (Finset.mem_filter.mpr ⟨hT, h⟩)
        exact ⟨C, Finset.mem_union_left _ hc, htc⟩

theorem solution {n ell : ℕ} (family : Ssc.Family n) (d : ℝ)
    (hdown : Ssc.Downward family) (hell : 0 < ell) (hd : 1 ≤ d)
    (hfew : ((Ssc.small family ell).card : ℝ) < d ^ ell) :
    ∃ containers : Ssc.Family n, (containers.card : ℝ) < d ^ ell ∧
      (∀ C ∈ containers, (C.card : ℝ) < 2 * ell * d) ∧
      ∀ S ∈ family, ∃ C ∈ containers, S ⊆ C := by
  classical
  let B := Ssc.small family ell
  obtain ⟨K, hK, hsizes, hcover⟩ := coverBranches d hd n ∅ Finset.univ family B
    (by simp) (by simp) (by simp)
    (fun S hS T _ hTS hcard => Finset.mem_filter.mpr ⟨hdown S hS T hTS, hcard⟩)
    (fun T ht => (Finset.mem_filter.mp ht).2) (by simpa [B] using hfew)
  exact ⟨K, lt_of_le_of_lt (by exact_mod_cast hK) hfew, hsizes, hcover⟩
