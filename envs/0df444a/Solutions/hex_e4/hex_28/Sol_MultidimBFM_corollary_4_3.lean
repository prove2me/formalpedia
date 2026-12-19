-- Prove2me | solution 1 for MultidimBFM.corollary_4_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:19:21.8751+00:00
-- url     : https://prove2.me/submissions/bf48f9bc-6787-4c1b-8561-33a3308073f7

import Mathlib
import Definitions.hex_06.hex_5e.Def_MultidimBFM_RandomPartition
open MultidimBFM

open Finset

private def flipSide {k : ℕ} (I : Finset (Fin k)) (w : Split k) : Split k :=
  fun i => if i ∈ I then !(w i) else w i

private theorem flipSide_twice {k : ℕ} (I : Finset (Fin k)) (w : Split k) :
    flipSide I (flipSide I w) = w := by
  funext i
  by_cases hi : i ∈ I <;> simp [flipSide, hi]

private theorem pack {k : ℕ} (A : Finset (Split k))
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      ∀ I : Finset (Fin k), I.card ≤ 1 →
      (∀ i, i ∉ I → a i = true ∨ b i = true ∨ c i = true ∨ d i = true) → False) :
    4 * A.card ≤ 2 ^ k := by
  classical
  let Cover (I : Finset (Fin k)) := ∃ a ∈ A, ∃ b ∈ A,
    ∀ i ∈ I, a i = true ∨ b i = true
  by_cases he : A.Nonempty
  · have hn : ¬ Cover univ := by
      rintro ⟨a, ha, b, hb, hab⟩
      exact h a ha b hb a ha b hb ∅ (by simp) fun i _ =>
        (hab i (mem_univ _)).imp_right Or.inl
    let D := univ.filter fun I => ¬ Cover I
    obtain ⟨I, hi, hm⟩ := exists_min_image D card ⟨univ, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
    have hi' := (mem_filter.mp hi).2
    obtain ⟨i, hit⟩ : I.Nonempty := by
      by_contra! hem
      obtain ⟨a, ha⟩ := he
      exact hi' ⟨a, ha, a, ha, by simp [hem]⟩
    have her : Cover (I.erase i) := by
      by_contra hc
      exact (card_erase_lt_of_mem hit).not_ge (hm _ (mem_filter.mpr ⟨mem_univ _, hc⟩))
    obtain ⟨a, ha, b, hb, hab⟩ := her
    have hco : ¬ Cover (univ \ I) := by
      rintro ⟨c, hc, d, hd, hcd⟩
      apply h a ha b hb c hc d hd {i} (by simp)
      intro j hj
      by_cases hjI : j ∈ I
      · exact (hab j (mem_erase.mpr ⟨by simpa using hj, hjI⟩)).imp_right Or.inl
      · exact Or.inr (Or.inr (hcd j (mem_sdiff.mpr ⟨mem_univ _, hjI⟩)))
    let E := A ∪ A.image (flipSide I)
    have hdis : Disjoint A (A.image (flipSide I)) := by
      apply disjoint_left.mpr
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
      exact hi' ⟨flipSide I y, hx, y, hy, by intro j hj; simp [flipSide, hj]⟩
    have hin (x : Split k) (hx : x ∈ E) : ∃ y ∈ A, ∀ j ∉ I, x j = y j := by
      rcases mem_union.mp hx with h1 | h2
      · exact ⟨x, h1, fun _ _ => rfl⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp h2
        exact ⟨y, hy, by intro j hj; simp [flipSide, hj]⟩
    have hdis' : Disjoint E (E.image (flipSide univ)) := by
      apply disjoint_left.mpr
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
      obtain ⟨z, hz, hz'⟩ := hin _ hx
      obtain ⟨t, ht, ht'⟩ := hin _ hy
      apply hco
      refine ⟨z, hz, t, ht, ?_⟩
      intro j hj
      have hj' := (mem_sdiff.mp hj).2
      rw [← hz' j hj', ← ht' j hj']
      simp [flipSide]
    have hcount := card_le_univ (E ∪ E.image (flipSide univ))
    have hcard (F : Finset (Split k)) (J : Finset (Fin k)) : (F.image (flipSide J)).card = F.card :=
      card_image_of_injective _ (Function.LeftInverse.injective (flipSide_twice J))
    rw [card_union_of_disjoint hdis', hcard, show E.card = A.card + A.card from
      (card_union_of_disjoint hdis).trans (by rw [hcard])] at hcount
    simpa [Split, Fintype.card_fun, show 4 * A.card = A.card + A.card + (A.card + A.card) by omega] using hcount
  · simp [not_nonempty_iff_eq_empty.mp he]

private theorem countGood {k : ℕ} (P : Split k → Prop) [DecidablePred P]
    (h : 4 * (univ.filter (fun w => ¬ P w)).card ≤ 2 ^ k) :
    1 / 2 ≤ splitProb (fun w => P w ∧ P (flipSide univ w)) := by
  classical
  let A := univ.filter (fun w => ¬ P w)
  let D := univ.filter (fun w => P w ∧ P (flipSide univ w))
  have hs : (univ : Finset (Split k)) ⊆ D ∪ (A ∪ A.image (flipSide univ)) := by
    intro w _
    by_cases hp : P w
    · by_cases hq : P (flipSide univ w)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hp, hq⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
          ⟨flipSide univ w, mem_filter.mpr ⟨mem_univ _, hq⟩, flipSide_twice _ _⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hp⟩))
  have hn := (card_le_card hs).trans (card_union_le _ _)
  have hu := card_union_le A (A.image (flipSide univ))
  have he : (A.image (flipSide univ)).card ≤ A.card := card_image_le
  have htot : (univ : Finset (Split k)).card = 2 ^ k := by simp [Split, Fintype.card_fun]
  rw [htot] at hn
  change 4 * A.card ≤ _ at h
  have ht : 2 ^ k ≤ 2 * D.card := by omega
  unfold splitProb
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mpr
  have h' : (2 : ℝ) ^ k ≤ 2 * (D.card : ℝ) := by exact_mod_cast ht
  rw [filter_congr_decidable univ (fun w => P w ∧ P (flipSide univ w)) _]
  change 1 / 2 * (2 : ℝ) ^ k ≤ D.card
  linarith

private theorem orient {k : ℕ} (P Q : Split k → Prop)
    (h : 1 / 2 ≤ splitProb P) (hs : ∀ w, P w → Q w ∨ Q (flipSide univ w)) :
    1 / 4 ≤ splitProb Q := by
  classical
  let A := univ.filter P
  let D := univ.filter Q
  have hs' : A ⊆ D ∪ D.image (flipSide univ) := by
    intro w hw
    rcases hs w (mem_filter.mp hw).2 with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨flipSide univ w, mem_filter.mpr ⟨mem_univ _, h2⟩, flipSide_twice _ _⟩)
  have hcard : A.card ≤ D.card + D.card := (card_le_card hs').trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hh : (A.card : ℝ) ≤ D.card + (D.card : ℝ) := by exact_mod_cast hcard
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  change 1 / 2 ≤ (A.card : ℝ) / 2 ^ k at h
  change 1 / 4 ≤ (D.card : ℝ) / 2 ^ k
  rw [le_div_iff₀ hp] at h ⊢
  linarith

theorem solution {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
    (hsub : IsSubadditive v) (B : ℝ) (hB : 0 ≤ B) :
    1 / 4 ≤ splitProb (fun ω =>
      optAlg owner v B c / 2 ≤ vStar owner v B c (U2 owner ω) ∧
        vStar owner v B c (U1 owner ω) ≤ vStar owner v B c (U2 owner ω) ∧
        optBench owner v B c / 4 ≤ vStar owner v B c (U1 owner ω)) := by
  classical
  let F (U : Finset (Fin n)) := U.powerset.filter fun S => totalCost owner c S ≤ B
  let g := vStar owner v B c
  have he (U) : (F U).Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    refine le_trans (le_of_eq ?_) hB
    simp only [totalCost, empty_inter]
    exact sum_eq_zero fun i _ => (hc i).2.1
  have hm (U S) (hs : S ⊆ U) (hb : totalCost owner c S ≤ B) : v S ≤ g U := by
    change v S ≤ fmax (F U) v
    rw [fmax, dif_pos (he U)]
    exact le_sup' v (mem_filter.mpr ⟨mem_powerset.mpr hs, hb⟩)
  have hcost (S T) (hst : S ⊆ T) : totalCost owner c S ≤ totalCost owner c T := by
    exact sum_le_sum fun i _ => (hc i).2.2 _ _ (inter_subset_inter hst (Subset.refl _))
  have hs (U V) : g (U ∪ V) ≤ g U + g V := by
    change fmax (F (U ∪ V)) v ≤ _
    rw [fmax, dif_pos (he _)]
    apply sup'_le
    intro T ht
    obtain ⟨ht', hb⟩ := mem_filter.mp ht
    have hh := hsub (T ∩ U) (T ∩ V)
    rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp ht')] at hh
    exact hh.trans (add_le_add (hm U _ inter_subset_right ((hcost _ T inter_subset_left).trans hb))
      (hm V _ inter_subset_right ((hcost _ T inter_subset_left).trans hb)))
  have ha (U V) (huv : U ⊆ V) : g U ≤ g V := by
    change fmax (F U) v ≤ _
    rw [fmax, dif_pos (he U)]
    apply sup'_le
    intro T ht
    have h := mem_filter.mp ht
    exact hm V T ((mem_powerset.mp h.1).trans huv) h.2
  have bench (i) : optBench owner v B c ≤ g (univ \ G owner i) := by
    unfold optBench fmax
    rw [dif_pos (show (univ.filter fun T => totalCost owner c T ≤ B).Nonempty by
      simpa [F] using he univ)]
    apply sup'_le
    intro T ht
    have hi : (univ : Finset (Fin k)).Nonempty := ⟨i, mem_univ _⟩
    rw [vMinusOne, fmin, dif_pos hi]
    refine (inf'_le _ (mem_univ i)).trans (hm _ _ ?_ ?_)
    · exact sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
    · exact (hcost _ T sdiff_subset).trans (mem_filter.mp ht).2
  have alg (w : Split k) : optAlg owner v B c ≤ g (U1 owner w) + g (U2 owner w) := by
    have h := hs (U1 owner w) (U2 owner w)
    have ht : U1 owner w ∪ U2 owner w = univ := by
      ext e
      simp [U1, U2]
    rw [ht] at h
    simpa [g, vStar, optAlg] using h
  let P := fun w : Split k => optBench owner v B c / 4 ≤ g (U2 owner w)
  have hg : 1 / 2 ≤ splitProb (fun w => P w ∧ P (flipSide univ w)) := by
    apply countGood
    apply pack
    intro a ha' b hb' d hd' e he' I hI H
    obtain ⟨i, hi⟩ : ∃ i, I ⊆ {i} := by
      by_cases hh : I.Nonempty
      · obtain ⟨i, hi⟩ := hh
        exact ⟨i, fun j hj => mem_singleton.mpr (card_le_one.mp hI j hj i hi)⟩
      · exact ⟨⟨0, hk⟩, by simp [not_nonempty_iff_eq_empty.mp hh]⟩
    have hs' : univ \ G owner i ⊆ (U2 owner a ∪ U2 owner b) ∪ (U2 owner d ∪ U2 owner e) := by
      intro t ht
      have hn : owner t ∉ I := fun h => (mem_sdiff.mp ht).2
        (mem_filter.mpr ⟨mem_univ _, mem_singleton.mp (hi h)⟩)
      simpa [U2, or_assoc] using H (owner t) hn
    have hbound := (bench i).trans ((ha _ _ hs').trans
      ((hs _ _).trans (add_le_add (hs _ _) (hs _ _))))
    simp only [mem_filter, mem_univ, true_and, P, not_le] at ha' hb' hd' he'
    linarith only [hbound, ha', hb', hd', he']
  refine orient _ _ hg ?_
  intro w hw
  have h1 : U1 owner (flipSide univ w) = U2 owner w := by ext e; simp [U1, U2, flipSide]
  have h2 : U2 owner (flipSide univ w) = U1 owner w := by ext e; simp [U1, U2, flipSide]
  dsimp [P] at hw
  rw [h2] at hw
  have hx := alg w
  rcases le_total (g (U1 owner w)) (g (U2 owner w)) with h | h
  · exact .inl ⟨by change _ ≤ g _; linarith, h, hw.2⟩
  · right
    rw [h1, h2]
    exact ⟨by change _ ≤ g _; linarith, h, hw.1⟩
