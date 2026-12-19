-- Prove2me | solution 1 for DeliberationMatching.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:17:16.008305+00:00
-- url     : https://prove2.me/submissions/2ce1bff0-f8ea-4193-bd31-4f799d1a1558

import Mathlib
import Definitions.hex_52.hex_c5.Def_DeliberationMatching_Protocol
import Definitions.hex_91.hex_bd.Def_DeliberationMatching_OptimalParameters

set_option autoImplicit false

open DeliberationMatching

open PctDistortion

private lemma wpos : 0 < wStar := by
  unfold wStar
  nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

private lemma arithmetic (s t p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : p + q = min s t) :
    ( (1 - lamStar) * (s + wStar * p + (t + wStar * q)) ≤ s + wStar * p → t ≤ s + 2*p ) ∧
    ( lamStar * (s + wStar * p + (t + wStar * q)) ≤ s + wStar * p → 3*t ≤ s + 2*p ) := by
  have hw := wpos
  have hw' : wStar ≤ 1 := by
    unfold wStar
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hl : 1 - lamStar = wStar / 2 := by unfold lamStar wStar; ring
  have hs : wStar ^ 2 = 2 - 2 * wStar := by
    unfold wStar
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have he : (1 - lamStar) * (s + wStar * p + (t + wStar * q)) =
      wStar * (s + t) / 2 + (1 - wStar) * min s t := by
    rw [hl, ← hm]
    linarith only [congrArg (fun x : ℝ => x * (p + q)) hs]
  constructor
  · intro h
    rcases le_total t s with hts|hst
    · linarith
    rw [min_eq_left hst] at he
    apply le_of_mul_le_mul_left _ hw
    linarith
  · intro h
    have hq' : t + 2*q ≤ s := by
      apply le_of_mul_le_mul_left _ hw
      linarith [mul_le_mul_of_nonneg_left (min_le_right s t) (sub_nonneg.mpr hw')]
    rw [min_eq_right (by linarith : t ≤ s)] at hm
    linarith

private lemma counts {V C : Type} [Fintype V] [Nonempty V] [Fintype C]
    (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ)
    (out : V → V → C → C → Prop) (hout : IsDeliberationOutcome D out)
    (Mt : C → C → Finset (V × V)) (hMt : IsMatchingSystem E Mt)
    (A B : C) (hAB : A ≠ B) :
    (1 - lamStar ≤ protocolWeight E out Mt wStar A B →
      ((prefSet E B A).card : ℝ) ≤ (prefSet E A B).card + 2 * (matchWins out Mt A B : ℝ)) ∧
    (lamStar ≤ protocolWeight E out Mt wStar A B →
      3 * ((prefSet E B A).card : ℝ) ≤ (prefSet E A B).card + 2 * (matchWins out Mt A B : ℝ)) := by
  classical
  let S := prefSet E A B
  let T := prefSet E B A
  let L := (Mt A B).filter (fun p => out p.1 p.2 A B)
  obtain ⟨⟨hm, hi, hj, hcard⟩, hswap⟩ := hMt A B hAB
  change (Mt A B).card = min S.card T.card at hcard
  have hcount : L.card + matchWins out Mt B A = (Mt A B).card := by
    unfold matchWins
    rw [hswap, Finset.filter_image, Finset.card_image_of_injective _ Prod.swap_injective]
    have hflip (p : V × V) : out p.swap.1 p.swap.2 B A ↔ ¬out p.1 p.2 A B :=
      (hout.1 p.2 p.1 B A).trans (hout.2.1 p.1 p.2 B A hAB.symm)
    simp only [hflip]
    exact Finset.card_filter_add_card_filter_not (s := Mt A B) (fun p => out p.1 p.2 A B)
  have hw := wpos
  have hs : (matchWins out Mt A B : ℝ) + matchWins out Mt B A =
      min ((prefSet E A B).card : ℝ) ((prefSet E B A).card : ℝ) := by
    exact_mod_cast hcount.trans hcard
  have ar := arithmetic _ _ (matchWins out Mt A B) (matchWins out Mt B A) (by positivity) (by positivity) hs
  have toNumerator (r : ℝ) (hr : 0 < r) (h : r ≤ protocolWeight E out Mt wStar A B) :
      r * (((prefSet E A B).card : ℝ) + wStar * matchWins out Mt A B +
        ((prefSet E B A).card + wStar * matchWins out Mt B A)) ≤
        (prefSet E A B).card + wStar * matchWins out Mt A B := by
    unfold protocolWeight at h
    have hp : 0 < score E out Mt wStar A B + score E out Mt wStar B A := by
      apply lt_of_le_of_ne (by unfold score; positivity)
      intro he
      rw [← he, div_zero] at h
      exact hr.not_ge h
    rw [le_div_iff₀ hp] at h
    unfold score at h
    rw [← add_div, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)] at h
    exact h
  have hl : 1 - lamStar = wStar / 2 := by unfold lamStar wStar; ring
  have hq : wStar ≤ 1 := by
    unfold wStar
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  exact ⟨fun h => ar.1 (toNumerator _ (by linarith) h), fun h => ar.2 (toNumerator _ (by linarith) h)⟩

private lemma sum_bound {V C : Type} [Fintype V] (E : Election V C)
    (out : V → V → C → C → Prop) (Mt : C → C → Finset (V × V)) (hMt : IsMatchingSystem E Mt)
    (A B : C) (hAB : A ≠ B) (g : V → ℝ) (a b k : ℝ)
    (hS : ∀ i ∈ prefSet E A B, a ≤ g i)
    (hT : ∀ i ∈ prefSet E B A, b ≤ g i)
    (hL : ∀ u v, out u v A B → a + b + k ≤ g u + g v) :
    (prefSet E A B).card * a + (prefSet E B A).card * b + matchWins out Mt A B * k ≤ ∑ i, g i := by
  classical
  let S := prefSet E A B
  let T := prefSet E B A
  let L := (Mt A B).filter (fun p => out p.1 p.2 A B)
  obtain ⟨⟨hm, hi, hj, hcard⟩, hswap⟩ := hMt A B hAB
  have surplus (f : V × V → V) (U : Finset V) (r : ℝ) (hb : ∀ i ∈ U, r ≤ g i)
      (hs : ∀ p ∈ L, f p ∈ U) (hin : Set.InjOn f L) :
      ∑ p ∈ L, (g (f p) - r) ≤ (∑ i ∈ U, g i) - U.card * r := by
    have sub : L.image f ⊆ U := Finset.image_subset_iff.mpr hs
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => g i - r) sub
      (fun i hi _ => sub_nonneg.mpr (hb i hi))
    rw [Finset.sum_image hin, Finset.sum_sub_distrib (s := U), Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have hs := surplus Prod.fst S a hS
    (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hm p (Finset.mem_filter.mp hp).1).2.2.1⟩)
    (fun p hp q hq => hi p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1)
  have ht := surplus Prod.snd T b hT
    (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hm p (Finset.mem_filter.mp hp).1).2.2.2⟩)
    (fun p hp q hq => hj p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1)
  have gain : L.card * k ≤ (∑ p ∈ L, (g p.1 - a)) + ∑ p ∈ L, (g p.2 - b) := by
    rw [← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    linarith only [hL p.1 p.2 (Finset.mem_filter.mp hp).2]
  have hpart : (∑ i ∈ S, g i) + (∑ i ∈ T, g i) = ∑ i, g i := by
    have he : T = Finset.univ.filter (fun i => ¬E.prefers i A B) := by
      apply Finset.filter_congr
      intro i _
      have : IsStrictTotalOrder C (E.prefers i) := E.isStrictTotalOrder i
      exact ⟨fun h => asymm h, fun h => ((trichotomous_of (E.prefers i) A B).resolve_left h).resolve_left hAB⟩
    rw [he]
    exact Finset.sum_filter_add_sum_filter_not _ (fun i => E.prefers i A B) g
  change S.card * a + T.card * b + L.card * k ≤ ∑ i, g i
  linarith only [hs, ht, gain, hpart]

private lemma win_pair {V C : Type} (D : V ⊕ C → V ⊕ C → ℝ)
    (out : V → V → C → C → Prop) (hout : IsDeliberationOutcome D out)
    {A B : C} (hAB : A ≠ B) {u v : V} (hp : out u v A B) :
    vcDist D u A + vcDist D v A ≤ vcDist D u B + vcDist D v B :=
  le_of_not_gt (mt (hout.2.2 u v B A) ((hout.2.1 u v A B hAB).mp hp))

set_option maxHeartbeats 1000000 in
private theorem via {V C : Type} [Fintype V] [Nonempty V] [Fintype C]
    (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ) (hD : IsPseudometric D) (hcons : Consistent E D)
    (out : V → V → C → C → Prop) (hout : IsDeliberationOutcome D out)
    (Mt : C → C → Finset (V × V)) (hMt : IsMatchingSystem E Mt)
    (A I B : C) (hai : A ≠ I) (hac : 1 - lamStar ≤ protocolWeight E out Mt wStar A I)
    (hcb : I = B ∨ (I ≠ B ∧ lamStar ≤ protocolWeight E out Mt wStar I B)) :
    socialCost D A ≤ 3 * socialCost D B := by
  classical
  let W := D (.inr A) (.inr B)
  let b := D (.inr I) (.inr B) / 2
  let a := W - b
  let X := fun v => vcDist D v I - vcDist D v A
  let Y := fun v => vcDist D v B - vcDist D v I
  let F := fun v => if 0 ≤ a then max (-a) (a + 2 * X v) else 0
  let G := fun v => b + min (Y v) (2 * Y v)
  have hb : 0 ≤ b := by
    unfold b
    linarith only [hD.1 (.inr I), hD.2.1 (.inr I) (.inr B), hD.2.2 (.inr I) (.inr B) (.inr I)]
  have hy (v : V) : -2 * b ≤ Y v := by
    unfold b Y vcDist
    linarith only [hD.2.1 (.inr I) (.inr B), hD.2.2 (.inl v) (.inr B) (.inr I)]
  have hf : 0 ≤ ∑ v, F v := by
    by_cases ha : 0 ≤ a
    · have hcnt := (counts E D out hout Mt hMt A I hai).1 hac
      have h := sum_bound E out Mt hMt A I hai F a (-a) (2 * a) (by
        intro i hi
        have hh := hcons i A I (Finset.mem_filter.mp hi).2
        simp only [F, if_pos ha, X]
        exact le_max_of_le_right (by linarith only [hh])) (by
        intro i _; simp only [F, if_pos ha]; exact le_max_left _ _) (by
        intro u v huv
        have hh := win_pair D out hout hai huv
        simp only [F, if_pos ha, X]
        exact le_trans (by linarith only [hh])
          (add_le_add (le_max_right (-a) (a + 2 * (vcDist D u I - vcDist D u A)))
            (le_max_right (-a) (a + 2 * (vcDist D v I - vcDist D v A)))))
      linarith only [h, mul_le_mul_of_nonneg_right hcnt ha]
    · simp [F, ha]
  have hg : 0 ≤ ∑ v, G v := by
    rcases hcb with rfl|⟨hne, hw⟩
    · apply Finset.sum_nonneg
      intro i _
      simpa [G, Y] using hb
    have hcnt := (counts E D out hout Mt hMt I B hne).2 hw
    have h := sum_bound E out Mt hMt I B hne G b (-3*b) (2*b) (by
      intro i hi
      have hh := hcons i I B (Finset.mem_filter.mp hi).2
      simp only [G, Y, min_def]
      split <;> linarith only [hh]) (by
      intro i _
      simp only [G, min_def]
      split <;> linarith only [hy i, hb]) (by
      intro u v huv
      have hpair : 0 ≤ Y u + Y v := by
        unfold Y; linarith only [win_pair D out hout hne huv]
      simp only [G, min_def]
      split_ifs <;> linarith only [hy u, hy v, hpair, hb])
    linarith only [h, mul_le_mul_of_nonneg_right hcnt hb]
  have point (v : V) : F v + G v ≤ 3 * vcDist D v B - vcDist D v A := by
    have h₁ : W ≤ vcDist D v A + vcDist D v B := by
      unfold W vcDist
      rw [← hD.2.1 (.inr A) (.inl v)]; exact hD.2.2 _ _ _
    have h₂ : 2*b ≤ vcDist D v I + vcDist D v B := by
      unfold b vcDist
      linarith only [hD.2.1 (.inr I) (.inl v), hD.2.2 (.inr I) (.inl v) (.inr B)]
    have h₃ : -W ≤ X v + Y v := by
      unfold W X Y vcDist
      linarith only [hD.2.1 (.inr A) (.inr B), hD.2.2 (.inl v) (.inr B) (.inr A)]
    have h₄ : G v ≤ b + Y v := add_le_add le_rfl (min_le_left _ _)
    have h₅ : G v ≤ b + 2 * Y v := add_le_add le_rfl (min_le_right _ _)
    unfold F a
    unfold X Y at h₃
    unfold Y at h₄ h₅
    unfold X
    split
    · rw [← max_add_add_right, max_le_iff]
      exact ⟨by linarith only [h₂,h₃,h₄], by linarith only [h₁,h₅]⟩
    · rename_i hneg
      linarith only [h₂,h₃,h₄,hneg]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => point v)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  unfold socialCost
  linarith only [h, hf, hg]

theorem solution {V C : Type} [Fintype V] [Nonempty V] [Fintype C]
    (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ) (hD : IsPseudometric D) (hcons : Consistent E D)
    (out : V → V → C → C → Prop) (hout : IsDeliberationOutcome D out)
    (Mt : C → C → Finset (V × V)) (hMt : IsMatchingSystem E Mt)
    (A : C) (hA : A ∈ protocolWinners E out Mt lamStar wStar) (B : C) :
    socialCost D A ≤ 3 * socialCost D B := by
  by_cases h : B = A
  · subst A
    have hp : 0 ≤ socialCost D B := by
      apply Finset.sum_nonneg
      intro v _
      unfold vcDist
      linarith only [hD.1 (.inl v), hD.2.1 (.inl v) (.inr B), hD.2.2 (.inl v) (.inr B) (.inl v)]
    linarith
  rcases hA B h with hab | ⟨c, hca, hcb, hac, hcb'⟩
  · exact via E D hD hcons out hout Mt hMt A B B (Ne.symm h) hab (.inl rfl)
  · exact via E D hD hcons out hout Mt hMt A c B hca.symm hac (.inr ⟨hcb, hcb'⟩)
