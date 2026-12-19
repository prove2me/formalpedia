-- Prove2me | solution 1 for MultidimBFM.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:49:39.025255+00:00
-- url     : https://prove2.me/submissions/d3de38a3-af71-47a1-ad44-c7b5acfe525e

import Mathlib
import Definitions.hex_ba.hex_39.Def_MultidimBFM_Setting

open MultidimBFM Finset

theorem L46_sub {n : ℕ} (g : Finset (Fin n) → ℝ) (hg0 : g ∅ = 0) (hsub : IsSubadditive g)
    (Val : ℝ) (hVal0 : 0 ≤ Val) (S : Finset (Fin n)) (θ : ℝ) (hθ : ∀ e ∈ S, g {e} ≤ θ) :
    ∀ X, X ⊆ S → Val < g X → ∃ T ⊆ X, g T ≤ Val ∧ Val - θ < g T := by
  intro X
  induction X using Finset.induction_on with
  | empty => intro _ h; rw [hg0] at h; linarith
  | insert a Y ha ih =>
    intro hX h
    have hYS : Y ⊆ S := (Finset.subset_insert a Y).trans hX
    by_cases hY : g Y ≤ Val
    · refine ⟨Y, Finset.subset_insert a Y, hY, ?_⟩
      have h1 : g (insert a Y) ≤ g {a} + g Y := by rw [Finset.insert_eq]; exact hsub _ _
      have h2 := hθ a (hX (Finset.mem_insert_self a Y))
      linarith
    · obtain ⟨T, hT, h1, h2⟩ := ih hYS (lt_of_not_ge hY)
      exact ⟨T, hT.trans (Finset.subset_insert a Y), h1, h2⟩

theorem L46_zero {n : ℕ} (g : Finset (Fin n) → ℝ) (hg0 : g ∅ = 0) (hsub : IsSubadditive g)
    (S : Finset (Fin n)) (hθ : ∀ e ∈ S, g {e} ≤ 0) : ∀ X, X ⊆ S → g X ≤ 0 := by
  intro X
  induction X using Finset.induction_on with
  | empty => intro _; rw [hg0]
  | insert a Y ha ih =>
    intro hX
    have hYS : Y ⊆ S := (Finset.subset_insert a Y).trans hX
    have h1 : g (insert a Y) ≤ g {a} + g Y := by rw [Finset.insert_eq]; exact hsub _ _
    have h2 := hθ a (hX (Finset.mem_insert_self a Y))
    have h3 := ih hYS
    linarith

theorem L46_le_fmax {α : Type*} (F : Finset α) (f : α → ℝ) (e : α) (he : e ∈ F) :
    f e ≤ fmax F f := by
  unfold fmax; rw [dif_pos ⟨e, he⟩]; exact Finset.le_sup' f he

theorem L46_fmax_nonneg {α : Type*} (F : Finset α) (f : α → ℝ) (hf : ∀ e, 0 ≤ f e) :
    0 ≤ fmax F f := by
  unfold fmax
  split_ifs with h
  · obtain ⟨e, he⟩ := h; exact (hf e).trans (Finset.le_sup' f he)
  · exact le_refl _

theorem L46_c_empty {n : ℕ} (c : Finset (Fin n) → ℝ) (hcnn : ∀ S, 0 ≤ c S)
    (hcsup : IsSuperadditive c) : c ∅ = 0 := by
  have h := hcsup ∅ ∅ (disjoint_empty_left _)
  rw [empty_union] at h
  have := hcnn ∅
  linarith

theorem L46_c_mono {n : ℕ} (c : Finset (Fin n) → ℝ) (hcnn : ∀ S, 0 ≤ c S)
    (hcsup : IsSuperadditive c) (T X : Finset (Fin n)) (h : T ⊆ X) : c T ≤ c X := by
  have h1 := hcsup T (X \ T) disjoint_sdiff
  rw [union_sdiff_of_subset h] at h1
  have := hcnn (X \ T)
  linarith

theorem solution {n : ℕ} (c : Finset (Fin n) → ℝ) (hcnn : ∀ S, 0 ≤ c S)
    (hcsup : IsSuperadditive c) (B : ℝ) (g : Finset (Fin n) → ℝ)
    (hg0 : g ∅ = 0) (hgnn : ∀ S, 0 ≤ g S) (hsub : IsSubadditive g)
    (Val : ℝ) (hVal0 : 0 ≤ Val) (S : Finset (Fin n))
    (hVal : 0 < Val ∨ 0 < fmax S (fun e => g {e})) (hS : c S ≤ B) :
    ∃ T ⊆ S, c T ≤ B / 2 ∧
      min (g S - Val) Val - fmax S (fun e => g {e}) < g T ∧ g T ≤ Val := by
  set θ := fmax S (fun e => g {e}) with hθdef
  set m := min (g S - Val) Val - θ with hmdef
  have hθe : ∀ e ∈ S, g {e} ≤ θ := fun e he => L46_le_fmax S (fun e => g {e}) e he
  have hθ0 : 0 ≤ θ := L46_fmax_nonneg S _ (fun e => hgnn _)
  have hm1 : m ≤ g S - Val - θ := by
    have := min_le_left (g S - Val) Val; linarith
  have hm2 : m ≤ Val - θ := by
    have := min_le_right (g S - Val) Val; linarith
  have hc0 := L46_c_empty c hcnn hcsup
  have hB : 0 ≤ B := (hcnn S).trans hS
  suffices H : ∃ X ⊆ S, c X ≤ B / 2 ∧ m < g X by
    obtain ⟨X, hXS, hXc, hXg⟩ := H
    by_cases hX : g X ≤ Val
    · exact ⟨X, hXS, hXc, hXg, hX⟩
    · obtain ⟨T, hTX, h1, h2⟩ := L46_sub g hg0 hsub Val hVal0 S θ hθe X hXS (lt_of_not_ge hX)
      refine ⟨T, hTX.trans hXS, ?_, by linarith, h1⟩
      exact (L46_c_mono c hcnn hcsup T X hTX).trans hXc
  rcases eq_or_lt_of_le hθ0 with hθz | hθp
  · -- θ = 0: g vanishes on subsets of S, and m ≤ -Val < 0
    have hVp : 0 < Val := by
      rcases hVal with h | h
      · exact h
      · rw [← hθz] at h; exact absurd h (lt_irrefl _)
    have hz := L46_zero g hg0 hsub S (fun e he => by rw [hθz]; exact hθe e he)
    have h2 := hz S (subset_refl _)
    refine ⟨∅, Finset.empty_subset _, by rw [hc0]; linarith, ?_⟩
    rw [hg0]; linarith
  · by_cases hSc : c S ≤ B / 2
    · refine ⟨S, subset_refl _, hSc, ?_⟩
      linarith
    · push Not at hSc
      have hne : (S.powerset.filter (fun P => B / 2 < c P)).Nonempty :=
        ⟨S, mem_filter.2 ⟨mem_powerset_self S, hSc⟩⟩
      obtain ⟨P, hPmem, hPmin⟩ := Finset.exists_min_image _ Finset.card hne
      rw [mem_filter, mem_powerset] at hPmem
      obtain ⟨hPS, hPc⟩ := hPmem
      have hPne : P.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        rw [hc0] at hPc; linarith
      obtain ⟨e, he⟩ := hPne
      set A := P.erase e with hAdef
      set C := S \ P with hCdef
      have hAS : A ⊆ S := (erase_subset e P).trans hPS
      have hAc : c A ≤ B / 2 := by
        by_contra hcon
        push Not at hcon
        have := hPmin A (mem_filter.2 ⟨mem_powerset.2 hAS, hcon⟩)
        have h2 : A.card < P.card := card_erase_lt_of_mem he
        omega
      have hCc : c C ≤ B / 2 := by
        have h1 := hcsup P C disjoint_sdiff
        rw [union_sdiff_of_subset hPS] at h1
        linarith
      have hSeq : S = A ∪ ({e} ∪ C) := by
        ext x
        simp only [hAdef, hCdef, mem_union, mem_erase, mem_singleton, mem_sdiff]
        constructor
        · intro hx
          by_cases hxP : x ∈ P
          · by_cases hxe : x = e
            · exact Or.inr (Or.inl hxe)
            · exact Or.inl ⟨hxe, hxP⟩
          · exact Or.inr (Or.inr ⟨hx, hxP⟩)
        · rintro (⟨_, hx⟩ | hx | ⟨hx, _⟩)
          · exact hPS hx
          · rw [hx]; exact hPS he
          · exact hx
      have hg1 : g S ≤ g A + (g {e} + g C) := by
        rw [hSeq]
        exact (hsub _ _).trans (by linarith [hsub {e} C])
      have hge := hθe e (hPS he)
      by_cases hA : m < g A
      · exact ⟨A, hAS, hAc, hA⟩
      · refine ⟨C, sdiff_subset, hCc, ?_⟩
        push Not at hA
        by_contra hcon
        push Not at hcon
        linarith
