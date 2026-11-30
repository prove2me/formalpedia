-- Prove2me | solution 1 for MildHamilton.Main.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:34:44.490157+00:00
-- url     : https://prove2.me/submissions/1a3319c6-fd76-4c69-9249-9a840c981e32

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Definitions.hex_6f.hex_36.Def_MildHamilton_Main_Hypergraph
import Theorems.hex_81.hex_90.Thm_MildHamilton_Main_theorem_3_2
section
open MildHamilton.Main
namespace MHx_CL
open Classical
set_option linter.unusedSectionVars false
section core
variable {α : Type*} [Fintype α] (H : SimpleGraph α)
theorem ec_le_nbr (Δ : ℕ) (hΔ : ∀ v (Y : Finset α), (Y.filter (H.Adj v)).card ≤ Δ)
    (X Y : Finset α) :
    (H.interedges X Y).card ≤ Δ * (Y.filter (fun y => ∃ x ∈ X, H.Adj x y)).card := by
  have h1 : (H.interedges X Y).image Prod.snd ⊆ Y.filter (fun y => ∃ x ∈ X, H.Adj x y) := by
    intro y hy
    simp only [Finset.mem_image] at hy
    obtain ⟨e, he, rfl⟩ := hy
    rw [SimpleGraph.mem_interedges_iff] at he
    simp only [Finset.mem_filter]
    exact ⟨he.2.1, e.1, he.1, he.2.2⟩
  calc (H.interedges X Y).card ≤ Δ * ((H.interedges X Y).image Prod.snd).card := by
        apply Finset.card_le_mul_card_image
        intro y _
        calc ((H.interedges X Y).filter (fun e => e.2 = y)).card
            ≤ (X.filter (H.Adj y)).card := by
              apply Finset.card_le_card_of_injOn Prod.fst
              · intro e he
                simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_interedges_iff] at he
                simp only [Finset.mem_coe, Finset.mem_filter]
                refine ⟨he.1.1, ?_⟩
                rw [← he.2]; exact he.1.2.2.symm
              · intro e he e' he' h
                simp only [Finset.mem_coe, Finset.mem_filter] at he he'
                exact Prod.ext h (he.2.trans he'.2.symm)
          _ ≤ Δ := hΔ y X
    _ ≤ Δ * (Y.filter (fun y => ∃ x ∈ X, H.Adj x y)).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card h1)
theorem ec_le_right (Δ : ℕ) (hΔ : ∀ v (Y : Finset α), (Y.filter (H.Adj v)).card ≤ Δ)
    (X Y : Finset α) : (H.interedges X Y).card ≤ Δ * Y.card :=
  (ec_le_nbr H Δ hΔ X Y).trans (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _))
theorem ec_union_right (X Y Z : Finset α) :
    (H.interedges X (Y ∪ Z)).card ≤ (H.interedges X Y).card + (H.interedges X Z).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro e he
  rw [SimpleGraph.mem_interedges_iff] at he
  rw [Finset.mem_union, SimpleGraph.mem_interedges_iff, SimpleGraph.mem_interedges_iff]
  rcases Finset.mem_union.1 he.2.1 with h | h
  · exact Or.inl ⟨he.1, h, he.2.2⟩
  · exact Or.inr ⟨he.1, h, he.2.2⟩
theorem ec_union_left (X Y Z : Finset α) :
    (H.interedges (X ∪ Y) Z).card ≤ (H.interedges X Z).card + (H.interedges Y Z).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro e he
  rw [SimpleGraph.mem_interedges_iff] at he
  rw [Finset.mem_union, SimpleGraph.mem_interedges_iff, SimpleGraph.mem_interedges_iff]
  rcases Finset.mem_union.1 he.1 with h | h
  · exact Or.inl ⟨h, he.2.1, he.2.2⟩
  · exact Or.inr ⟨h, he.2.1, he.2.2⟩
theorem ec_mono_right (X Y Z : Finset α) (h : Y ⊆ Z) :
    (H.interedges X Y).card ≤ (H.interedges X Z).card :=
  Finset.card_le_card (H.interedges_mono (subset_refl X) h)
noncomputable def ball (K : Finset α) (x : α) : ℕ → Finset α
  | 0 => {x}
  | j + 1 => ball K x j ∪ K.filter (fun y => ∃ z ∈ ball K x j, H.Adj z y)
theorem ball_sub (K : Finset α) (x : α) (hx : x ∈ K) : ∀ j, ball H K x j ⊆ K
  | 0 => by simpa [ball] using hx
  | j + 1 => by
      simp only [ball]
      exact Finset.union_subset (ball_sub K x hx j) (Finset.filter_subset _ _)
theorem ball_mono (K : Finset α) (x : α) (j : ℕ) : ball H K x j ⊆ ball H K x (j + 1) := by
  simp only [ball]; exact Finset.subset_union_left
theorem ball_walk (K : Finset α) (x : α) (hx : x ∈ K) : ∀ j, ∀ y ∈ ball H K x j,
    ∃ q : H.Walk x y, (∀ z ∈ q.support, z ∈ K) ∧ q.length ≤ j
  | 0 => by
      intro y hy
      simp only [ball, Finset.mem_singleton] at hy
      subst hy
      exact ⟨SimpleGraph.Walk.nil, by simpa using hx, by simp⟩
  | j + 1 => by
      intro y hy
      simp only [ball, Finset.mem_union, Finset.mem_filter] at hy
      rcases hy with hy | ⟨hyK, z, hz, hzy⟩
      · obtain ⟨q, hq, hl⟩ := ball_walk K x hx j y hy
        exact ⟨q, hq, by omega⟩
      · obtain ⟨q, hq, hl⟩ := ball_walk K x hx j z hz
        refine ⟨q.concat hzy, ?_, ?_⟩
        · intro w hw
          rw [SimpleGraph.Walk.support_concat, List.mem_append,
            List.mem_singleton] at hw
          rcases hw with hw | hw
          · exact hq w hw
          · rw [hw]; exact hyK
        · rw [SimpleGraph.Walk.length_concat]; omega
theorem ball_growth (K : Finset α) (x : α) (hx : x ∈ K) (γ : ℝ) (hγ : 0 ≤ γ)
    (hexp : ∀ S ⊆ K, 2 * S.card ≤ K.card →
      γ * (S.card : ℝ) ≤ 16 * (((K \ S).filter (fun y => ∃ z ∈ S, H.Adj z y)).card : ℝ)) :
    ∀ j : ℕ, K.card < 2 * (ball H K x j).card ∨ (1 + γ / 16) ^ j ≤ ((ball H K x j).card : ℝ)
  | 0 => Or.inr (by simp [ball])
  | j + 1 => by
      have hm := Finset.card_le_card (ball_mono H K x j)
      rcases ball_growth K x hx γ hγ hexp j with h | h
      · left; omega
      · by_cases h2 : K.card < 2 * (ball H K x j).card
        · left; omega
        · replace h2 : 2 * (ball H K x j).card ≤ K.card := by omega
          right
          set B := ball H K x j
          set N := (K \ B).filter (fun y => ∃ z ∈ B, H.Adj z y)
          have hN := hexp B (ball_sub H K x hx j) h2
          have hsub : B ∪ N ⊆ ball H K x (j + 1) := by
            simp only [ball]
            apply Finset.union_subset_union (le_refl _)
            intro y hy
            simp only [N, Finset.mem_filter, Finset.mem_sdiff] at hy ⊢
            exact ⟨hy.1.1, hy.2⟩
          have hdisj : Disjoint B N := by
            rw [Finset.disjoint_left]
            intro y hyB hyN
            simp only [N, Finset.mem_filter, Finset.mem_sdiff] at hyN
            exact hyN.1.2 hyB
          have hc : ((B.card : ℝ) + N.card) ≤ (ball H K x (j + 1)).card := by
            have := Finset.card_le_card hsub
            rw [Finset.card_union_of_disjoint hdisj] at this
            exact_mod_cast this
          have hB0 : (0 : ℝ) ≤ B.card := by positivity
          rw [pow_succ]
          nlinarith [mul_le_mul_of_nonneg_right h (by linarith : (0:ℝ) ≤ 1 + γ / 16)]
theorem diam_K (K : Finset α) (γ : ℝ) (hγ : 0 ≤ γ) (j0 : ℕ)
    (hj0 : (Fintype.card α : ℝ) < (1 + γ / 16) ^ j0)
    (hexp : ∀ S ⊆ K, 2 * S.card ≤ K.card →
      γ * (S.card : ℝ) ≤ 16 * (((K \ S).filter (fun y => ∃ z ∈ S, H.Adj z y)).card : ℝ))
    (x y : α) (hx : x ∈ K) (hy : y ∈ K) :
    ∃ q : H.Walk x y, (∀ z ∈ q.support, z ∈ K) ∧ q.length ≤ 2 * j0 := by
  have big : ∀ u ∈ K, K.card < 2 * (ball H K u j0).card := by
    intro u hu
    rcases ball_growth H K u hu γ hγ hexp j0 with h | h
    · exact h
    · exfalso
      have h1 : ((ball H K u j0).card : ℝ) ≤ Fintype.card α := by
        exact_mod_cast Finset.card_le_univ _
      linarith
  have hbx := big x hx
  have hby := big y hy
  have hne : ¬ Disjoint (ball H K x j0) (ball H K y j0) := by
    intro hd
    have := Finset.card_le_card (Finset.union_subset (ball_sub H K x hx j0) (ball_sub H K y hy j0))
    rw [Finset.card_union_of_disjoint hd] at this
    omega
  obtain ⟨z, hzx, hzy⟩ := Finset.not_disjoint_iff.1 hne
  obtain ⟨q1, hq1, hl1⟩ := ball_walk H K x hx j0 z hzx
  obtain ⟨q2, hq2, hl2⟩ := ball_walk H K y hy j0 z hzy
  refine ⟨q1.append q2.reverse, ?_, ?_⟩
  · intro w hw
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hw
    rcases hw with hw | hw
    · exact hq1 w hw
    · exact hq2 w hw
  · rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega
theorem core (Δ : ℕ) (hΔpos : 0 < Δ) (hΔ : ∀ v (Y : Finset α), (Y.filter (H.Adj v)).card ≤ Δ)
    (p γ : ℝ) (hγ : 0 < γ)
    (hcut : ∀ S : Finset α, p * (S.card : ℝ) * (Sᶜ.card : ℝ) ≤ ((H.interedges S Sᶜ).card : ℝ))
    (hp : γ * Δ ≤ p * Fintype.card α)
    (U : Finset α) (hU : 12 * (U.card : ℝ) ≤ γ * Fintype.card α)
    (j0 : ℕ) (hj0 : (Fintype.card α : ℝ) < (1 + γ / 16) ^ j0) :
    ∃ W : Finset α, Disjoint W U ∧ γ * (W.card : ℝ) ≤ 6 * U.card ∧
      ∀ x y, x ∉ U ∪ W → y ∉ U ∪ W →
        ∃ q : H.Walk x y, (∀ z ∈ q.support, z ∉ U ∪ W) ∧ q.length ≤ 2 * j0 := by
  set n : ℝ := (Fintype.card α : ℝ) with hn
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔpos
  have hnn : 0 ≤ n := by rw [hn]; positivity
  have hn0 : 0 < n := by
    rcases hnn.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hp; nlinarith [mul_pos hγ hΔr]
  have hp0 : 0 < p := by
    by_contra h0; push_neg at h0
    nlinarith [mul_pos hγ hΔr, mul_nonpos_of_nonpos_of_nonneg h0 hn0.le]
  let good : Finset α → Prop := fun W => Disjoint W U ∧ (W = ∅ ∨ (4 * (W.card : ℝ) ≤ 3 * n ∧
    16 * ((H.interedges W (U ∪ W)ᶜ).card : ℝ) < γ * Δ * W.card))
  let F : Finset (Finset α) := Finset.univ.filter good
  have hF : (∅ : Finset α) ∈ F := by
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.disjoint_empty_left _, Or.inl rfl⟩
  obtain ⟨W, hWF, hWmax⟩ := Finset.exists_max_image F Finset.card ⟨∅, hF⟩
  have hgW : good W := by simpa [F] using hWF
  have hcompl : ∀ S : Finset α, ((Sᶜ).card : ℝ) = n - S.card := by
    intro S
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ S)]
  have hu0 : (0 : ℝ) ≤ U.card := by positivity
  have hWb : γ * (W.card : ℝ) ≤ 6 * U.card := by
    rcases hgW.2 with h0 | ⟨h4, h16⟩
    · rw [h0]; simp only [Finset.card_empty, Nat.cast_zero, mul_zero]; positivity
    · have hc := hcut W
      have hsplit : (H.interedges W Wᶜ).card ≤
          (H.interedges W U).card + (H.interedges W (U ∪ W)ᶜ).card := by
        have hsub : Wᶜ ⊆ U ∪ (U ∪ W)ᶜ := by
          intro z hz
          by_cases hzU : z ∈ U
          · exact Finset.mem_union_left _ hzU
          · apply Finset.mem_union_right
            simp only [Finset.mem_compl, Finset.mem_union] at hz ⊢
            tauto
        exact (ec_mono_right H W _ _ hsub).trans (ec_union_right H W U _)
      have hWU : ((H.interedges W U).card : ℝ) ≤ Δ * U.card := by
        exact_mod_cast ec_le_right H Δ hΔ W U
      have hsplitR : ((H.interedges W Wᶜ).card : ℝ) ≤
          (H.interedges W U).card + (H.interedges W (U ∪ W)ᶜ).card := by exact_mod_cast hsplit
      rw [hcompl W] at hc
      have hw0 : (0 : ℝ) ≤ W.card := by positivity
      have h1 : p * W.card * (n / 4) ≤ p * W.card * (n - W.card) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : γ * Δ * W.card ≤ p * n * W.card := mul_le_mul_of_nonneg_right hp hw0
      have key : Δ * (3 * (γ * W.card)) ≤ Δ * (16 * U.card) := by nlinarith
      have := le_of_mul_le_mul_left key hΔr
      linarith
  set K : Finset α := (U ∪ W)ᶜ with hK
  have hUW : Disjoint U W := hgW.1.symm
  have hKc : (K.card : ℝ) = n - U.card - W.card := by
    rw [hK, hcompl, Finset.card_union_of_disjoint hUW]; push_cast; ring
  have hwn : 2 * (W.card : ℝ) ≤ n := by
    have : γ * (2 * W.card) ≤ γ * n := by linarith
    exact le_of_mul_le_mul_left this hγ
  have hexpE : ∀ S ⊆ K, 2 * S.card ≤ K.card →
      γ * Δ * (S.card : ℝ) ≤ 16 * ((H.interedges S (K \ S)).card : ℝ) := by
    intro S hSK hS2
    by_contra hlt
    push_neg at hlt
    have hSne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp [SimpleGraph.interedges_empty_left] at hlt
    have hWS : Disjoint W S := by
      rw [Finset.disjoint_right]
      intro z hz hzW
      have := hSK hz
      simp only [hK, Finset.mem_compl, Finset.mem_union] at this
      exact this (Or.inr hzW)
    have hSU : Disjoint S U := by
      rw [Finset.disjoint_left]
      intro z hz hzU
      have := hSK hz
      simp only [hK, Finset.mem_compl, Finset.mem_union] at this
      exact this (Or.inl hzU)
    have hset : (U ∪ (W ∪ S))ᶜ = K \ S := by
      ext z; simp only [hK, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]; tauto
    have hWK : 16 * ((H.interedges W K).card : ℝ) ≤ γ * Δ * W.card := by
      rcases hgW.2 with h0 | ⟨_, h16⟩
      · rw [h0]; simp [SimpleGraph.interedges_empty_left]
      · exact h16.le
    have hsplit : (H.interedges (W ∪ S) (K \ S)).card ≤
        (H.interedges W K).card + (H.interedges S (K \ S)).card :=
      (ec_union_left H W S _).trans
        (Nat.add_le_add_right (ec_mono_right H W _ _ Finset.sdiff_subset) _)
    have hsplitR : ((H.interedges (W ∪ S) (K \ S)).card : ℝ) ≤
        (H.interedges W K).card + (H.interedges S (K \ S)).card := by exact_mod_cast hsplit
    have hcardWS : ((W ∪ S).card : ℝ) = W.card + S.card := by
      rw [Finset.card_union_of_disjoint hWS]; push_cast; ring
    have hS2R : 2 * (S.card : ℝ) ≤ K.card := by exact_mod_cast hS2
    have hgood : good (W ∪ S) := by
      refine ⟨Finset.disjoint_union_left.2 ⟨hgW.1, hSU⟩, Or.inr ⟨?_, ?_⟩⟩
      · rw [hcardWS]; linarith
      · rw [hset, hcardWS]; nlinarith
    have hmem : W ∪ S ∈ F := by simp [F, hgood]
    have hle := hWmax (W ∪ S) hmem
    rw [Finset.card_union_of_disjoint hWS] at hle
    have := hSne.card_pos
    omega
  have hexpV : ∀ S ⊆ K, 2 * S.card ≤ K.card →
      γ * (S.card : ℝ) ≤ 16 * (((K \ S).filter (fun y => ∃ z ∈ S, H.Adj z y)).card : ℝ) := by
    intro S hSK hS2
    have h1 := hexpE S hSK hS2
    have h2 : ((H.interedges S (K \ S)).card : ℝ) ≤
        Δ * (((K \ S).filter (fun y => ∃ z ∈ S, H.Adj z y)).card : ℝ) := by
      exact_mod_cast ec_le_nbr H Δ hΔ S (K \ S)
    have key : Δ * (γ * S.card) ≤ Δ * (16 * (((K \ S).filter (fun y => ∃ z ∈ S, H.Adj z y)).card : ℝ)) := by
      nlinarith
    exact le_of_mul_le_mul_left key hΔr
  refine ⟨W, hgW.1, hWb, ?_⟩
  intro x y hx hy
  obtain ⟨q, hq, hl⟩ := diam_K H K γ hγ.le j0 hj0 hexpV x y (Finset.mem_compl.2 hx)
    (Finset.mem_compl.2 hy)
  exact ⟨q, fun z hz => Finset.mem_compl.1 (hq z hz), hl⟩
end core
end MHx_CL
end
section
open MildHamilton.Main
namespace MHx_CL
open Classical
theorem count_lemma {V : Type*} (G : SimpleGraph V) {k : ℕ} (a b : Fin k → V) (T : Finset V)
    (hT : T = Finset.univ.image a ∪ Finset.univ.image b)
    (hmult : ∀ x : V, (Finset.univ.filter fun i => a i = x).card +
      (Finset.univ.filter fun i => b i = x).card ≤ 10)
    (I : Finset (Fin k)) (S : Finset V) :
    ∑ i ∈ I, ((S.filter (G.Adj (a i))).card + (S.filter (G.Adj (b i))).card) ≤
      10 * ∑ v ∈ S, nbrCount G v T := by
  have e : ∀ f : Fin k → V, ∑ i, (S.filter (G.Adj (f i))).card =
      ∑ v ∈ S, (Finset.univ.filter (fun i => G.Adj (f i) v)).card := by
    intro f
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hfib : ∀ (f : Fin k → V), (∀ i, f i ∈ T) → ∀ v,
      (Finset.univ.filter (fun i => G.Adj (f i) v)).card =
        ∑ x ∈ T.filter (fun x => G.Adj v x), (Finset.univ.filter (fun i => f i = x)).card := by
    intro f hf v
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := T.filter (fun x => G.Adj v x))]
    · apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro i _
      have hx' := (Finset.mem_filter.1 hx).2
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hx'.symm, h⟩
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
      simp only [Finset.coe_filter, Set.mem_setOf_eq]
      exact ⟨hf i, hi.symm⟩
  have haT : ∀ i, a i ∈ T := fun i => by
    rw [hT]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hbT : ∀ i, b i ∈ T := fun i => by
    rw [hT]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  calc ∑ i ∈ I, ((S.filter (G.Adj (a i))).card + (S.filter (G.Adj (b i))).card)
      ≤ ∑ i, ((S.filter (G.Adj (a i))).card + (S.filter (G.Adj (b i))).card) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ I)
    _ = ∑ v ∈ S, ((Finset.univ.filter (fun i => G.Adj (a i) v)).card +
          (Finset.univ.filter (fun i => G.Adj (b i) v)).card) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e a, e b]
    _ ≤ ∑ v ∈ S, 10 * nbrCount G v T := by
        apply Finset.sum_le_sum
        intro v _
        rw [hfib a haT v, hfib b hbT v, ← Finset.sum_add_distrib]
        unfold nbrCount
        calc ∑ x ∈ T.filter (fun x => G.Adj v x), ((Finset.univ.filter (fun i => a i = x)).card +
              (Finset.univ.filter (fun i => b i = x)).card)
            ≤ ∑ x ∈ T.filter (fun x => G.Adj v x), 10 := Finset.sum_le_sum (fun x _ => hmult x)
          _ = 10 * (T.filter (fun x => G.Adj v x)).card := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = 10 * ∑ v ∈ S, nbrCount G v T := (Finset.mul_sum _ _ _).symm
theorem pow_bound (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) < (1 + γ / 16) ^ ⌈32 * γ⁻¹ * Real.log (2 * N)⌉₊ := by
  set j := ⌈32 * γ⁻¹ * Real.log (2 * N)⌉₊
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hj : 32 * γ⁻¹ * Real.log (2 * N) ≤ j := Nat.le_ceil _
  have hlog1 : γ / 32 ≤ Real.log (1 + γ / 16) := by
    have := Real.one_sub_inv_le_log_of_pos (by linarith : (0:ℝ) < 1 + γ / 16)
    have h2 : γ / 32 ≤ 1 - (1 + γ / 16)⁻¹ := by
      rw [show 1 - (1 + γ / 16)⁻¹ = (γ / 16) / (1 + γ / 16) by field_simp; ring]
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hγ1 hγ.le]
    linarith
  have hpos : 0 < (1 + γ / 16) ^ j := by positivity
  rw [← Real.exp_log hpos, Real.log_pow]
  have key : Real.log (2 * N) ≤ j * Real.log (1 + γ / 16) := by
    calc Real.log (2 * N) = (32 * γ⁻¹ * Real.log (2 * N)) * (γ / 32) := by
          field_simp
      _ ≤ j * Real.log (1 + γ / 16) := mul_le_mul hj hlog1 (by positivity) (by positivity)
  calc (N : ℝ) < 2 * N := by linarith
    _ = Real.exp (Real.log (2 * N)) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp (j * Real.log (1 + γ / 16)) := Real.exp_le_exp.2 key
end MHx_CL
end
section
open MildHamilton.Main
namespace MHx_CL
theorem nm_union {β : Type*} {inst : DecidableEq β} {s t : Finset β} {x : β} (h1 : x ∉ s) (h2 : x ∉ t) :
    x ∉ @Union.union _ (@Finset.instUnion _ inst) s t := by
  intro h
  rcases Finset.mem_union.1 h with h | h
  · exact h1 h
  · exact h2 h
theorem m_union_left {β : Type*} {inst : DecidableEq β} {s t : Finset β} {x : β} (h1 : x ∈ s) :
    x ∈ @Union.union _ (@Finset.instUnion _ inst) s t :=
  Finset.mem_union_left _ h1
end MHx_CL
open Classical in
theorem MHx_CL.claim1_explicit :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (R : Finset V) (p γ β : ℝ)
      (k : ℕ) (a b : Fin k → V) (T : Finset V),
      3 ≤ R.card → IsCutDense (G.induce (R : Set V)) p →
      0 < inducedMaxDegree G R →
      0 < γ → γ ≤ 1 → γ * (inducedMaxDegree G R : ℝ) ≤ p * (R.card : ℝ) →
      (∀ i, a i ∉ R ∧ b i ∉ R) →
      T = Finset.univ.image a ∪ Finset.univ.image b →
      0 < β → β < 1 →
      (∀ x : V, (Finset.univ.filter fun i => a i = x).card +
        (Finset.univ.filter fun i => b i = x).card ≤ 10) →
      (∀ x ∈ T, β * (inducedMaxDegree G R : ℝ) ≤ (nbrCount G x R : ℝ)) →
      (∀ v ∈ R, (nbrCount G v T : ℝ) ≤
        β * γ ^ 2 * (inducedMaxDegree G R : ℝ) / (100000 * Real.log (2 * (R.card : ℝ)))) →
      ∀ (I : Finset (Fin k)) (U : Finset V), U ⊆ R →
        (U.card : ℝ) ≤ (2 * (100 * γ⁻¹ * Real.log (2 * (R.card : ℝ))) - 3) * ((I.card : ℝ) - 1) →
        ∃ i ∈ I, ∃ P : G.Walk (a i) (b i), P.IsPath ∧
          (P.length : ℝ) ≤ 100 * γ⁻¹ * Real.log (2 * (R.card : ℝ)) ∧
          internalVerts P ⊆ R \ U := by
  intro V _ G R p γ β k a b T hR3 hcut hΔ0 hγ hγ1 hp hab hT hβ hβ1 hmult hTdeg hRdeg I U hUR hUcard
  set n : ℝ := (R.card : ℝ) with hn
  set L : ℝ := Real.log (2 * n) with hL
  set Δ : ℕ := inducedMaxDegree G R with hΔdef
  have hn3 : (3:ℝ) ≤ n := by rw [hn]; exact_mod_cast hR3
  have hL0 : 0.69 < L := by
    have h2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have := Real.log_two_gt_d9
    linarith
  have hΔr : (0:ℝ) < Δ := by exact_mod_cast hΔ0
  have hγi : 1 ≤ γ⁻¹ := one_le_inv_iff₀.2 ⟨hγ, hγ1⟩
  set D : ℝ := β * γ ^ 2 * Δ / (100000 * L) with hD
  have hDCL : D * (100000 * L) = β * γ ^ 2 * Δ := by
    rw [hD]; field_simp
  have hD0 : 0 ≤ D := by positivity
  have haT : ∀ i, a i ∈ T := fun i => by
    rw [hT]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hbT : ∀ i, b i ∈ T := fun i => by
    rw [hT]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hsumS : ∀ S ⊆ R, ((∑ v ∈ S, nbrCount G v T : ℕ) : ℝ) ≤ S.card * D := by
    intro S hS
    push_cast
    calc ∑ v ∈ S, (nbrCount G v T : ℝ) ≤ ∑ v ∈ S, D :=
          Finset.sum_le_sum (fun v hv => hRdeg v (hS hv))
      _ = S.card * D := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlow1 : 2 * β * Δ * (I.card : ℝ) ≤
      ((∑ i ∈ I, ((R.filter (G.Adj (a i))).card + (R.filter (G.Adj (b i))).card) : ℕ) : ℝ) := by
    push_cast
    calc 2 * β * Δ * (I.card : ℝ) = ∑ i ∈ I, (β * Δ + β * Δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum (fun i _ => add_le_add (hTdeg _ (haT i)) (hTdeg _ (hbT i)))
  have hI1 : 2 * β * Δ * (I.card : ℝ) ≤ 10 * (n * D) := by
    have h1 := MHx_CL.count_lemma G a b T hT hmult I R
    have h2 : ((∑ i ∈ I, ((R.filter (G.Adj (a i))).card + (R.filter (G.Adj (b i))).card) : ℕ) : ℝ)
        ≤ 10 * ((∑ v ∈ R, nbrCount G v T : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 := hsumS R (subset_refl R)
    linarith
  have hβΔ : 0 < β * Δ := by positivity
  have hIb : (I.card : ℝ) * (100000 * L) ≤ 5 * n * γ ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hI1 (by positivity : (0:ℝ) ≤ 100000 * L)
    rw [show 10 * (n * D) * (100000 * L) = 10 * n * (D * (100000 * L)) by ring, hDCL] at h
    have h' : (β * Δ) * (2 * ((I.card : ℝ) * (100000 * L))) ≤ (β * Δ) * (2 * (5 * n * γ ^ 2)) := by
      linarith
    have := le_of_mul_le_mul_left h' hβΔ
    linarith
  set ℓ : ℝ := 100 * γ⁻¹ * L with hℓ
  have hℓγ : ℓ * γ = 100 * L := by rw [hℓ]; field_simp
  have hℓ2 : 2 ≤ ℓ := by
    have : L ≤ γ⁻¹ * L := le_mul_of_one_le_left (by linarith) hγi
    rw [hℓ]; nlinarith
  have hU0 : (0:ℝ) ≤ U.card := by positivity
  have hIpos : 1 ≤ I.card := by
    by_contra h0
    have : I.card = 0 := by omega
    rw [this] at hUcard
    push_cast at hUcard
    linarith
  have hIposR : (1:ℝ) ≤ I.card := by exact_mod_cast hIpos
  have hU2 : (U.card : ℝ) ≤ 2 * ℓ * I.card := by nlinarith
  have hUγ : (U.card : ℝ) * γ ≤ 200 * L * I.card := by
    have := mul_le_mul_of_nonneg_right hU2 hγ.le
    calc (U.card : ℝ) * γ ≤ 2 * ℓ * I.card * γ := this
      _ = 2 * (ℓ * γ) * I.card := by ring
      _ = 200 * L * I.card := by rw [hℓγ]; ring
  have hUsmall : 100 * (U.card : ℝ) ≤ γ * n := by
    have h1 : (U.card : ℝ) * γ * 100000 ≤ 1000 * n * γ ^ 2 := by nlinarith
    have h2 : γ * (100000 * (U.card : ℝ)) ≤ γ * (1000 * (γ * n)) := by nlinarith
    have := le_of_mul_le_mul_left h2 hγ
    linarith
  have hcardα : (Fintype.card ↥(R : Set V) : ℝ) = n := by rw [hn]; simp
  let Uα : Finset ↥(R : Set V) := Finset.univ.filter (fun x => (x : V) ∈ U)
  have hUα : Uα.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro x hx
      simp only [Uα, Finset.coe_filter, Finset.mem_univ, true_and] at hx
      exact hx
    · exact Subtype.val_injective.injOn
  have hUαR : (Uα.card : ℝ) ≤ U.card := by exact_mod_cast hUα
  have hΔH : ∀ v (Y : Finset ↥(R : Set V)), (Y.filter ((G.induce (R : Set V)).Adj v)).card ≤ Δ := by
    intro v Y
    rw [hΔdef]
    unfold inducedMaxDegree
    refine le_trans (Finset.card_le_card ?_) ((G.induce (R : Set V)).degree_le_maxDegree v)
    intro y hy
    rw [SimpleGraph.mem_neighborFinset]
    exact (Finset.mem_filter.1 hy).2
  obtain ⟨W, _hWU, hWb, hconn⟩ := MHx_CL.core (G.induce (R : Set V)) Δ hΔ0 hΔH p γ hγ hcut
    (by rw [hcardα]; exact hp) Uα (by rw [hcardα]; linarith) ⌈32 * γ⁻¹ * L⌉₊
    (by rw [hcardα]; exact MHx_CL.pow_bound γ hγ hγ1 R.card (by omega))
  have hW6 : γ * (W.card : ℝ) ≤ 6 * U.card := by linarith
  have hexists : ∃ i ∈ I, (∃ x : ↥(R : Set V), (x ∉ Uα ∧ x ∉ W) ∧ G.Adj (a i) x) ∧
      (∃ y : ↥(R : Set V), (y ∉ Uα ∧ y ∉ W) ∧ G.Adj y (b i)) := by
    by_contra hno
    let S : Finset V := U ∪ W.map (Function.Embedding.subtype _)
    have hSR : S ⊆ R := by
      intro v hv
      rcases Finset.mem_union.1 hv with h | h
      · exact hUR h
      · obtain ⟨w, _, rfl⟩ := Finset.mem_map.1 h
        exact w.2
    have hScard : (S.card : ℝ) ≤ U.card + W.card := by
      have := Finset.card_union_le U (W.map (Function.Embedding.subtype _))
      rw [Finset.card_map] at this
      exact_mod_cast this
    let c : Fin k → V := fun i =>
      if (∃ x : ↥(R : Set V), (x ∉ Uα ∧ x ∉ W) ∧ G.Adj (a i) x) then b i else a i
    have hcT : ∀ i, c i ∈ T := by
      intro i; simp only [c]; split_ifs
      · exact hbT i
      · exact haT i
    have hsub : ∀ i ∈ I, R.filter (G.Adj (c i)) ⊆ S.filter (G.Adj (c i)) := by
      intro i hi v hv
      obtain ⟨hvR, hadj⟩ := Finset.mem_filter.1 hv
      refine Finset.mem_filter.2 ⟨?_, hadj⟩
      by_contra hvS
      let x : ↥(R : Set V) := ⟨v, Finset.mem_coe.2 hvR⟩
      have hx : x ∉ Uα ∧ x ∉ W := by
        constructor
        · intro h
          apply hvS
          apply Finset.mem_union_left
          simp only [Uα, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h
        · intro h
          apply hvS
          apply Finset.mem_union_right
          exact Finset.mem_map.2 ⟨x, h, rfl⟩
      by_cases hc : (∃ x : ↥(R : Set V), (x ∉ Uα ∧ x ∉ W) ∧ G.Adj (a i) x)
      · have hci : c i = b i := by simp only [c]; rw [if_pos hc]
        rw [hci] at hadj
        exact hno ⟨i, hi, hc, x, hx, hadj.symm⟩
      · have hci : c i = a i := by simp only [c]; rw [if_neg hc]
        rw [hci] at hadj
        exact hc ⟨x, hx, hadj⟩
    have hle1 : β * Δ * (I.card : ℝ) ≤
        ((∑ i ∈ I, ((S.filter (G.Adj (a i))).card + (S.filter (G.Adj (b i))).card) : ℕ) : ℝ) := by
      have hstep : ∀ i ∈ I, β * Δ ≤
          (((S.filter (G.Adj (a i))).card + (S.filter (G.Adj (b i))).card : ℕ) : ℝ) := by
        intro i hi
        have h1 := hTdeg (c i) (hcT i)
        have h2 : nbrCount G (c i) R ≤ (S.filter (G.Adj (c i))).card :=
          Finset.card_le_card (hsub i hi)
        have h3 : (S.filter (G.Adj (c i))).card ≤
            (S.filter (G.Adj (a i))).card + (S.filter (G.Adj (b i))).card := by
          by_cases hc : (∃ x : ↥(R : Set V), (x ∉ Uα ∧ x ∉ W) ∧ G.Adj (a i) x)
          · rw [show c i = b i from if_pos hc]; omega
          · rw [show c i = a i from if_neg hc]; omega
        have h4 : (nbrCount G (c i) R : ℝ) ≤
            (((S.filter (G.Adj (a i))).card + (S.filter (G.Adj (b i))).card : ℕ) : ℝ) := by
          exact_mod_cast h2.trans h3
        linarith
      calc β * Δ * (I.card : ℝ) = ∑ i ∈ I, β * Δ := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ i ∈ I, ((((S.filter (G.Adj (a i))).card +
              (S.filter (G.Adj (b i))).card : ℕ)) : ℝ) := Finset.sum_le_sum hstep
        _ = _ := by push_cast; rfl
    have key : β * Δ * (I.card : ℝ) ≤ 10 * (S.card * D) := by
      have h1 := MHx_CL.count_lemma G a b T hT hmult I S
      have h2 : ((∑ i ∈ I, ((S.filter (G.Adj (a i))).card + (S.filter (G.Adj (b i))).card) : ℕ) : ℝ)
          ≤ 10 * ((∑ v ∈ S, nbrCount G v T : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 := hsumS S hSR
      linarith
    have hγS : γ * (S.card : ℝ) ≤ 7 * U.card := by nlinarith
    have k1 : γ * (β * Δ * I.card) ≤ 10 * (7 * U.card) * D := by
      calc γ * (β * Δ * I.card) ≤ γ * (10 * (S.card * D)) := mul_le_mul_of_nonneg_left key hγ.le
        _ = 10 * (γ * S.card) * D := by ring
        _ ≤ 10 * (7 * U.card) * D := by gcongr
    have k2 : γ * (β * Δ * I.card) * (100000 * L) ≤ 70 * U.card * (β * γ ^ 2 * Δ) := by
      calc γ * (β * Δ * I.card) * (100000 * L) ≤ 10 * (7 * U.card) * D * (100000 * L) :=
            mul_le_mul_of_nonneg_right k1 (by positivity)
        _ = 70 * U.card * (D * (100000 * L)) := by ring
        _ = 70 * U.card * (β * γ ^ 2 * Δ) := by rw [hDCL]
    have k3 : (β * γ * Δ) * ((I.card : ℝ) * (100000 * L)) ≤ (β * γ * Δ) * (70 * (U.card * γ)) := by
      calc (β * γ * Δ) * ((I.card : ℝ) * (100000 * L)) = γ * (β * Δ * I.card) * (100000 * L) := by
            ring
        _ ≤ 70 * U.card * (β * γ ^ 2 * Δ) := k2
        _ = (β * γ * Δ) * (70 * (U.card * γ)) := by ring
    have k4 := le_of_mul_le_mul_left k3 (by positivity)
    have hIL : 0 < (I.card : ℝ) * L := by positivity
    linarith
  obtain ⟨i, hi, ⟨x, hx, hax⟩, ⟨y, hy, hyb⟩⟩ := hexists
  obtain ⟨q, hq, hql⟩ := hconn x y (MHx_CL.nm_union hx.1 hx.2) (MHx_CL.nm_union hy.1 hy.2)
  let f : (G.induce (R : Set V)) →g G := (SimpleGraph.Embedding.induce (G := G) (R : Set V)).toHom
  have hf : ∀ w, f w = (w : V) := fun w => rfl
  have hax' : G.Adj (a i) (f x) := by rw [hf]; exact hax
  have hyb' : G.Adj (f y) (b i) := by rw [hf]; exact hyb
  let W0 : G.Walk (a i) (b i) := SimpleGraph.Walk.cons hax' ((q.map f).concat hyb')
  have hW0len : W0.length = q.length + 2 := by
    simp only [W0, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat,
      SimpleGraph.Walk.length_map]
  have hW0supp : ∀ z ∈ W0.support, z = a i ∨ z = b i ∨ ∃ w ∈ q.support, (w : V) = z := by
    intro z hz
    simp only [W0, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
      SimpleGraph.Walk.support_map, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_singleton] at hz
    rcases hz with h | ⟨w, hw, h⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨w, hw, h⟩)
    · rcases h with h | h
      · exact Or.inr (Or.inl h)
      · simp at h
  refine ⟨i, hi, W0.bypass, W0.bypass_isPath, ?_, ?_⟩
  · have hlen : W0.bypass.length ≤ 2 * ⌈32 * γ⁻¹ * L⌉₊ + 2 := by
      have := W0.length_bypass_le_length
      omega
    have hlenR : (W0.bypass.length : ℝ) ≤ 2 * (⌈32 * γ⁻¹ * L⌉₊ : ℝ) + 2 := by exact_mod_cast hlen
    have hceil : (⌈32 * γ⁻¹ * L⌉₊ : ℝ) < 32 * γ⁻¹ * L + 1 := Nat.ceil_lt_add_one (by positivity)
    have : L ≤ γ⁻¹ * L := le_mul_of_one_le_left (by linarith) hγi
    linarith
  · intro z hz
    unfold internalVerts at hz
    simp only [Finset.mem_erase, List.mem_toFinset] at hz
    rcases hW0supp z (W0.support_bypass_subset_support hz.2.2) with h | h | ⟨w, hw, hwz⟩
    · exact absurd h hz.2.1
    · exact absurd h hz.1
    · have hwq := hq w hw
      rw [← hwz]
      refine Finset.mem_sdiff.2 ⟨w.2, ?_⟩
      intro hwU
      apply hwq
      apply MHx_CL.m_union_left
      simp only [Uα, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hwU
end
section
open MildHamilton.Main
namespace MHx_CL
open Classical in
theorem internal_card_le {V : Type} {G : SimpleGraph V} {u v : V} (P : G.Walk u v) (hP : P.IsPath)
    (r : ℕ) (hr : 1 ≤ r) (hl : P.length ≤ r) : (internalVerts P).card + 1 ≤ r := by
  unfold internalVerts
  have hu : u ∈ P.support.toFinset := List.mem_toFinset.2 P.start_mem_support
  have h1 := Finset.card_erase_add_one hu
  have h3 : P.support.toFinset.card ≤ P.length + 1 := by
    rw [← SimpleGraph.Walk.length_support]; exact List.toFinset_card_le _
  by_cases huv : u = v
  · subst huv
    have h0 : P.length = 0 := by
      rw [SimpleGraph.Walk.isPath_iff_eq_nil.1 hP, SimpleGraph.Walk.length_nil]
    have := Finset.card_erase_le (s := P.support.toFinset.erase u) (a := u)
    omega
  · have hv : v ∈ P.support.toFinset.erase u :=
      Finset.mem_erase.2 ⟨Ne.symm huv, List.mem_toFinset.2 P.end_mem_support⟩
    have h2 := Finset.card_erase_add_one hv
    omega
theorem mem_filter' {β : Type*} {p : β → Prop} {inst : DecidablePred p} {s : Finset β} {x : β}
    (h1 : x ∈ s) (h2 : p x) : x ∈ @Finset.filter β p inst s :=
  Finset.mem_filter.2 ⟨h1, h2⟩
end MHx_CL
open Classical in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (R : Finset V) (p γ β : ℝ)
      (k : ℕ) (a b : Fin k → V) (T : Finset V),
      3 ≤ R.card → IsCutDense (G.induce (R : Set V)) p →
      0 < inducedMaxDegree G R →
      0 < γ → γ ≤ 1 → γ * (inducedMaxDegree G R : ℝ) ≤ p * (R.card : ℝ) →
      (∀ i, a i ∉ R ∧ b i ∉ R) →
      T = Finset.univ.image a ∪ Finset.univ.image b →
      0 < β → β < 1 →
      (∀ x : V, (Finset.univ.filter fun i => a i = x).card +
        (Finset.univ.filter fun i => b i = x).card ≤ 10) →
      (∀ x ∈ T, β * (inducedMaxDegree G R : ℝ) ≤ (nbrCount G x R : ℝ)) →
      (∀ v ∈ R, (nbrCount G v T : ℝ) ≤
        β * γ ^ 2 * (inducedMaxDegree G R : ℝ) / (C * Real.log (2 * (R.card : ℝ)))) →
      ∃ P : ∀ i, G.Walk (a i) (b i),
        (∀ i, (P i).IsPath) ∧
        (∀ i, internalVerts (P i) ⊆ R) ∧
        (∀ i j, i ≠ j → Disjoint (internalVerts (P i)) (internalVerts (P j))) ∧
        ∀ i, ((P i).length : ℝ) ≤ C / γ * Real.log (2 * (R.card : ℝ)) := by
  refine ⟨100000, by norm_num, ?_⟩
  intro V _ G R p γ β k a b T hR3 hcut hΔ0 hγ hγ1 hp hab hT hβ hβ1 hmult hTdeg hRdeg
  set L : ℝ := Real.log (2 * (R.card : ℝ)) with hL
  set ℓ : ℝ := 100 * γ⁻¹ * L with hℓ
  have hn3 : (3:ℝ) ≤ R.card := by exact_mod_cast hR3
  have hL0 : 0.69 < L := by
    have h2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have := Real.log_two_gt_d9
    linarith
  have hγi : 1 ≤ γ⁻¹ := one_le_inv_iff₀.2 ⟨hγ, hγ1⟩
  have hLγ : L ≤ γ⁻¹ * L := le_mul_of_one_le_left (by linarith) hγi
  have hℓ2 : 2 ≤ ℓ := by rw [hℓ]; nlinarith
  set r : ℕ := ⌊ℓ⌋₊ with hr
  have hr2 : 2 ≤ r := by
    rw [hr]; exact Nat.le_floor (by norm_num; linarith)
  have hrℓ : (r : ℝ) ≤ ℓ := Nat.floor_le (by linarith)
  let E : Finset (Fin k × Finset V) := (Finset.univ : Finset (Fin k × Finset V)).filter
    (fun e => e.2 ⊆ R ∧ ∃ P : G.Walk (a e.1) (b e.1), P.IsPath ∧ (P.length : ℝ) ≤ ℓ ∧
      internalVerts P = e.2)
  let H : BipartiteHypergraph (Fin k) V := ⟨E⟩
  have hedge : ∀ e ∈ H.edges, e.2.card + 1 ≤ r := by
    intro e he
    obtain ⟨_, _, P, hP, hl, hint⟩ := Finset.mem_filter.1 he
    rw [← hint]
    apply MHx_CL.internal_card_le P hP r (by omega)
    rw [hr]; exact Nat.le_floor hl
  have hτ : ∀ S : Finset (Fin k),
      TauGreaterThan (H.link S) ((2 * (r : ℤ) - 3) * ((S.card : ℤ) - 1)) := by
    intro S U hU hcov
    by_cases hS : S.card = 0
    · rw [hS] at hU
      push_cast at hU
      have : (0 : ℤ) ≤ U.card := by positivity
      have : (2 : ℤ) ≤ r := by exact_mod_cast hr2
      linarith
    have hS1 : (1 : ℝ) ≤ S.card := by
      have : 1 ≤ S.card := Nat.one_le_iff_ne_zero.2 hS
      exact_mod_cast this
    let U' : Finset V := R.filter (fun v => v ∈ U)
    have hU'R : U' ⊆ R := Finset.filter_subset _ _
    have hU'U : (U'.card : ℝ) ≤ U.card := by
      have : U'.card ≤ U.card := Finset.card_le_card (fun v hv => (Finset.mem_filter.1 hv).2)
      exact_mod_cast this
    have hUR : (U.card : ℝ) ≤ (2 * (r : ℝ) - 3) * ((S.card : ℝ) - 1) := by
      have := (Int.cast_le (R := ℝ)).2 hU
      push_cast at this
      exact this
    have hmono : (2 * (r : ℝ) - 3) * ((S.card : ℝ) - 1) ≤ (2 * ℓ - 3) * ((S.card : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    obtain ⟨i, hi, P, hP, hl, hint⟩ := MHx_CL.claim1_explicit V G R p γ β k a b T hR3 hcut hΔ0 hγ hγ1
      hp hab hT hβ hβ1 hmult hTdeg hRdeg S U' hU'R (by linarith)
    have hmem : (i, internalVerts P) ∈ H.edges := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun v hv => (Finset.mem_sdiff.1 (hint hv)).1,
        P, hP, hl, rfl⟩
    have hlink : internalVerts P ∈ H.link S := by
      unfold BipartiteHypergraph.link
      exact Finset.mem_image.2 ⟨(i, internalVerts P), MHx_CL.mem_filter' hmem hi, rfl⟩
    apply hcov _ hlink
    rw [Finset.disjoint_left]
    intro v hv hvU
    have := Finset.mem_sdiff.1 (hint hv)
    exact this.2 (Finset.mem_filter.2 ⟨this.1, hvU⟩)
  obtain ⟨f, hf, hdisj⟩ := theorem_3_2 H r hedge hτ
  have hfE : ∀ i, f i ⊆ R ∧ ∃ P : G.Walk (a i) (b i), P.IsPath ∧ (P.length : ℝ) ≤ ℓ ∧
      internalVerts P = f i := fun i => (Finset.mem_filter.1 (hf i)).2
  choose hfR P hP hl hint using hfE
  refine ⟨P, hP, fun i => (hint i).symm ▸ hfR i, ?_, ?_⟩
  · intro i j hij
    rw [hint i, hint j]
    exact hdisj i j hij
  · intro i
    have h1 : ℓ ≤ 100000 / γ * L := by
      rw [hℓ, div_eq_mul_inv]
      have : 0 ≤ γ⁻¹ * L := by positivity
      nlinarith
    exact (hl i).trans h1
end
