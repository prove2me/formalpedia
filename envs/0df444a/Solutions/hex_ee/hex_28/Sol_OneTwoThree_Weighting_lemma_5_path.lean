-- Prove2me | solution 1 for OneTwoThree.Weighting.lemma_5_path
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T02:12:25.768725+00:00
-- url     : https://prove2.me/submissions/d1df78ac-4bb9-4f5e-97cc-74a8ff911c60

import Mathlib
import Definitions.hex_e6.hex_4f.Def_OneTwoThree_Weighting_Setting

open Finset SimpleGraph OneTwoThree.Weighting

namespace OneTwoThreePortLem5

section ParityJoin

variable {V : Type*} [Fintype V] [DecidableEq V]

private def incCount (G : SimpleGraph V) [DecidableRel G.Adj] (E₀ : Finset (Sym2 V)) (v : V) : ℕ :=
  #((G.neighborFinset v).filter fun w => s(v, w) ∈ E₀)

private lemma odd_incCount_symmDiff_singleton (G : SimpleGraph V) [DecidableRel G.Adj]
    (E₀ : Finset (Sym2 V)) {x y : V} (hxy : G.Adj x y) (v : V) :
    Odd (incCount G (symmDiff E₀ {s(x, y)}) v) ↔
      (Odd (incCount G E₀ v) ↔ ¬ (v = x ∨ v = y)) := by
  unfold incCount
  by_cases hvx : v = x
  · subst hvx
    have hyN : y ∈ G.neighborFinset v := (G.mem_neighborFinset v y).mpr hxy
    have hxy_ne : v ≠ y := hxy.ne
    by_cases hmem : s(v, y) ∈ E₀
    · have hfilt : (G.neighborFinset v).filter (fun w => s(v, w) ∈ symmDiff E₀ {s(v, y)}) =
          ((G.neighborFinset v).filter (fun w => s(v, w) ∈ E₀)).erase y := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase,
          Sym2.eq_iff]
        constructor
        · rintro ⟨hwN, ⟨hwE, hne⟩ | ⟨heq, hwNE⟩⟩
          · refine ⟨fun h => hne (by simp [h]), hwN, hwE⟩
          · rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact absurd hmem hwNE
            · exact absurd rfl hxy_ne
        · rintro ⟨hwy, hwN, hwE⟩
          refine ⟨hwN, Or.inl ⟨hwE, ?_⟩⟩
          rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact hwy h
          · exact hxy_ne h
      have hy_in : y ∈ (G.neighborFinset v).filter (fun w => s(v, w) ∈ E₀) :=
        Finset.mem_filter.mpr ⟨hyN, hmem⟩
      rw [hfilt, Finset.card_erase_of_mem hy_in]
      have hpos : 1 ≤ #((G.neighborFinset v).filter fun w => s(v, w) ∈ E₀) :=
        Finset.card_pos.mpr ⟨y, hy_in⟩
      simp only [true_or, not_true_eq_false, iff_false]
      rw [Nat.odd_iff, Nat.odd_iff]
      omega
    · have hfilt : (G.neighborFinset v).filter (fun w => s(v, w) ∈ symmDiff E₀ {s(v, y)}) =
          insert y ((G.neighborFinset v).filter (fun w => s(v, w) ∈ E₀)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert,
          Sym2.eq_iff]
        constructor
        · rintro ⟨hwN, ⟨hwE, _⟩ | ⟨heq, _⟩⟩
          · exact Or.inr ⟨hwN, hwE⟩
          · rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact Or.inl rfl
            · exact absurd rfl hxy_ne
        · rintro (rfl | ⟨hwN, hwE⟩)
          · exact ⟨hyN, Or.inr ⟨Or.inl ⟨trivial, rfl⟩, hmem⟩⟩
          · refine ⟨hwN, Or.inl ⟨hwE, ?_⟩⟩
            rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
            · exact hmem hwE
            · exact hxy_ne rfl
      have hy_not : y ∉ (G.neighborFinset v).filter (fun w => s(v, w) ∈ E₀) := by
        simp [hmem]
      rw [hfilt, Finset.card_insert_of_notMem hy_not]
      simp only [true_or, not_true_eq_false, iff_false]
      rw [Nat.odd_iff, Nat.odd_iff]
      omega
  · by_cases hvy : v = y
    · subst hvy
      have hxN : x ∈ G.neighborFinset v := (G.mem_neighborFinset v x).mpr hxy.symm
      have hyx_ne : v ≠ x := hxy.ne.symm
      by_cases hmem : s(x, v) ∈ E₀
      · have hfilt : (G.neighborFinset v).filter (fun w => s(v, w) ∈ symmDiff E₀ {s(x, v)}) =
            ((G.neighborFinset v).filter (fun w => s(v, w) ∈ E₀)).erase x := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase,
            Sym2.eq_iff]
          constructor
          · rintro ⟨hwN, ⟨hwE, hne⟩ | ⟨heq, hwNE⟩⟩
            · refine ⟨fun h => hne (by simp [h]), hwN, hwE⟩
            · rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact absurd rfl hyx_ne
              · rw [Sym2.eq_swap] at hwNE; exact absurd hmem hwNE
          · rintro ⟨hwx, hwN, hwE⟩
            refine ⟨hwN, Or.inl ⟨hwE, ?_⟩⟩
            rintro (⟨h, _⟩ | ⟨_, h⟩)
            · exact hyx_ne h
            · exact hwx h
        have hx_in : x ∈ (G.neighborFinset v).filter (fun w => s(v, w) ∈ E₀) :=
          Finset.mem_filter.mpr ⟨hxN, by rwa [Sym2.eq_swap]⟩
        rw [hfilt, Finset.card_erase_of_mem hx_in]
        have hpos : 1 ≤ #((G.neighborFinset v).filter fun w => s(v, w) ∈ E₀) :=
          Finset.card_pos.mpr ⟨x, hx_in⟩
        simp only [or_true, not_true_eq_false, iff_false]
        rw [Nat.odd_iff, Nat.odd_iff]
        omega
      · have hfilt : (G.neighborFinset v).filter (fun w => s(v, w) ∈ symmDiff E₀ {s(x, v)}) =
            insert x ((G.neighborFinset v).filter (fun w => s(v, w) ∈ E₀)) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert,
            Sym2.eq_iff]
          constructor
          · rintro ⟨hwN, ⟨hwE, _⟩ | ⟨heq, _⟩⟩
            · exact Or.inr ⟨hwN, hwE⟩
            · rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact absurd rfl hyx_ne
              · exact Or.inl rfl
          · rintro (rfl | ⟨hwN, hwE⟩)
            · exact ⟨hxN, Or.inr ⟨Or.inr ⟨trivial, rfl⟩, by rwa [Sym2.eq_swap]⟩⟩
            · refine ⟨hwN, Or.inl ⟨hwE, ?_⟩⟩
              rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
              · exact hyx_ne rfl
              · rw [Sym2.eq_swap] at hwE; exact hmem hwE
        have hx_not : x ∉ (G.neighborFinset v).filter (fun w => s(v, w) ∈ E₀) := by
          simp [Sym2.eq_swap, hmem]
        rw [hfilt, Finset.card_insert_of_notMem hx_not]
        simp only [or_true, not_true_eq_false, iff_false]
        rw [Nat.odd_iff, Nat.odd_iff]
        omega
    · have hfilt : (G.neighborFinset v).filter (fun w => s(v, w) ∈ symmDiff E₀ {s(x, y)}) =
          (G.neighborFinset v).filter (fun w => s(v, w) ∈ E₀) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ⟨hwN, ⟨hwE, _⟩ | ⟨⟨h1, _⟩ | ⟨h2, _⟩, _⟩⟩
          · exact ⟨hwN, hwE⟩
          · exact absurd h1 hvx
          · exact absurd h2 hvy
        · rintro ⟨hwN, hwE⟩
          refine ⟨hwN, Or.inl ⟨hwE, ?_⟩⟩
          rintro (⟨h1, _⟩ | ⟨h2, _⟩)
          · exact hvx h1
          · exact hvy h2
      rw [hfilt]
      simp [hvx, hvy]

private lemma exists_toggle_walk (G : SimpleGraph V) [DecidableRel G.Adj]
    {u w : V} (q : G.Walk u w) (E₀ : Finset (Sym2 V)) (hE₀ : ∀ e ∈ E₀, e ∈ G.edgeSet) :
    ∃ E₁ : Finset (Sym2 V), (∀ e ∈ E₁, e ∈ G.edgeSet) ∧
      ∀ v : V, Odd (incCount G E₁ v) ↔
        (if u = w then Odd (incCount G E₀ v)
         else (Odd (incCount G E₀ v) ↔ ¬ (v = u ∨ v = w))) := by
  induction q generalizing E₀ with
  | nil =>
    exact ⟨E₀, hE₀, fun v => by simp⟩
  | @cons a b c hab q' ih =>
    let E' : Finset (Sym2 V) := symmDiff E₀ {s(a, b)}
    have hE' : ∀ e ∈ E', e ∈ G.edgeSet := by
      intro e he
      rw [Finset.mem_symmDiff, Finset.mem_singleton] at he
      rcases he with ⟨he0, _⟩ | ⟨rfl, _⟩
      · exact hE₀ e he0
      · exact G.mem_edgeSet.mpr hab
    obtain ⟨E₁, hE₁, hpar₁⟩ := ih E' hE'
    refine ⟨E₁, hE₁, fun v => ?_⟩
    have hstep := odd_incCount_symmDiff_singleton G E₀ hab v
    have hq := hpar₁ v
    have hab_ne : a ≠ b := hab.ne
    by_cases hbc : b = c
    · subst hbc
      simp only [↓reduceIte, hab_ne] at hq ⊢
      exact hq.trans hstep
    · simp only [hbc, ↓reduceIte] at hq
      have hq' : Odd (incCount G E₁ v) ↔ (Odd (incCount G E' v) ↔ ¬ (v = b ∨ v = c)) := hq
      have hstep' : Odd (incCount G E' v) ↔ (Odd (incCount G E₀ v) ↔ ¬ (v = a ∨ v = b)) := hstep
      have hprop : ∀ (P Q R A B C : Prop),
          (P ↔ (Q ↔ ¬ (B ∨ C))) → (Q ↔ (R ↔ ¬ (A ∨ B))) →
          ¬ (A ∧ B) → ¬ (B ∧ C) →
          ((A ↔ C) → (P ↔ R)) ∧ (¬ (A ∧ C) → (P ↔ (R ↔ ¬ (A ∨ C)))) := by
        intro P Q R A B C h1 h2 hAB hBC
        by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp_all
      have hres := hprop (Odd (incCount G E₁ v)) (Odd (incCount G E' v)) (Odd (incCount G E₀ v))
        (v = a) (v = b) (v = c) hq' hstep'
        (fun ⟨h1, h2⟩ => hab_ne (h1.symm.trans h2))
        (fun ⟨h1, h2⟩ => hbc (h1.symm.trans h2))
      by_cases hac : a = c
      · subst hac
        simp only [↓reduceIte]
        exact hres.1 Iff.rfl
      · simp only [hac, ↓reduceIte]
        exact hres.2 fun ⟨h1, h2⟩ => hac (h1.symm.trans h2)

private lemma exists_parity_edgeSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (V₀ : Finset V) (hV₀ : Even #V₀) :
    ∃ E₀ : Finset (Sym2 V), (∀ e ∈ E₀, e ∈ G.edgeSet) ∧
      ∀ v : V, Odd (incCount G E₀ v) ↔ v ∈ V₀ := by
  suffices h : ∀ n : ℕ, ∀ V₀ : Finset V, #V₀ = 2 * n →
      ∃ E₀ : Finset (Sym2 V), (∀ e ∈ E₀, e ∈ G.edgeSet) ∧
        ∀ v : V, Odd (incCount G E₀ v) ↔ v ∈ V₀ by
    obtain ⟨n, hn⟩ := hV₀
    exact h n V₀ (by omega)
  intro n
  induction n with
  | zero =>
    intro V₀ hcard
    have hempty : V₀ = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hempty
    exact ⟨∅, by simp, fun v => by simp [incCount]⟩
  | succ m ih =>
    intro V₀ hcard
    have hne : V₀.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hne
    have hcard_u : #(V₀.erase u) = 2 * m + 1 := by rw [Finset.card_erase_of_mem hu]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < #(V₀.erase u))
    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
    have hwV : w ∈ V₀ := (Finset.mem_erase.mp hw).2
    let V₁ : Finset V := (V₀.erase u).erase w
    have hcard₁ : #V₁ = 2 * m := by
      dsimp only [V₁]; rw [Finset.card_erase_of_mem hw]; omega
    obtain ⟨E₁, hE₁, hpar₁⟩ := ih V₁ hcard₁
    obtain ⟨q⟩ := hG u w
    obtain ⟨E₂, hE₂, hpar₂⟩ := exists_toggle_walk G q E₁ hE₁
    refine ⟨E₂, hE₂, fun v => ?_⟩
    have hv2 := hpar₂ v
    simp only [hwu.symm, ↓reduceIte] at hv2
    rw [hv2, hpar₁ v]
    simp only [V₁, Finset.mem_erase]
    by_cases hvu : v = u
    · subst hvu; simp [hu]
    · by_cases hvw : v = w
      · subst hvw; simp [hwV]
      · simp [hvu, hvw]

end ParityJoin

section WeightingHelpers

private lemma finset_sum_weight_of_subset {β : Type*} [DecidableEq β]
    {I S A : Finset β} (hSI : S ⊆ I) (hAS : A ⊆ S) :
    ∑ e ∈ I, (if e ∈ S then if e ∈ A then (1 : ℕ) else 3 else 2) =
      2 * (I.card - S.card) + A.card + 3 * (S.card - A.card) := by
  have hdisj : Disjoint (I \ S) (A ∪ (S \ A)) := Finset.disjoint_left.mpr fun x hx1 hx2 => by
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx1).2
    rcases Finset.mem_union.mp hx2 with hxA | hxSA
    · exact hxS (hAS hxA)
    · exact hxS (Finset.mem_sdiff.mp hxSA).1
  have hdisjA : Disjoint A (S \ A) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 h1
  have hI_eq : I = (I \ S) ∪ (A ∪ (S \ A)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun hxI => by by_cases hxS : x ∈ S <;> by_cases hxA : x ∈ A <;> tauto,
      by rintro (⟨hxI, _⟩ | hxA | ⟨hxS, _⟩); exacts [hxI, hSI (hAS hxA), hSI hxS]⟩
  have hsub_card : (I \ S).card = I.card - S.card := by
    have := Finset.card_sdiff_add_card_eq_card hSI; omega
  have hSA_card : (S \ A).card = S.card - A.card := by
    have := Finset.card_sdiff_add_card_eq_card hAS; omega
  have h1 : ∑ e ∈ I \ S, (if e ∈ S then if e ∈ A then (1 : ℕ) else 3 else 2) =
      2 * (I.card - S.card) := by
    have hc : ∑ e ∈ I \ S, (if e ∈ S then if e ∈ A then (1 : ℕ) else 3 else 2) =
        ∑ _e ∈ I \ S, 2 := Finset.sum_congr rfl fun e he => by simp [(Finset.mem_sdiff.mp he).2]
    rw [hc, Finset.sum_const, smul_eq_mul, hsub_card, mul_comm]
  have h2 : ∑ e ∈ A, (if e ∈ S then if e ∈ A then (1 : ℕ) else 3 else 2) = A.card := by
    have hc : ∑ e ∈ A, (if e ∈ S then if e ∈ A then (1 : ℕ) else 3 else 2) = ∑ _e ∈ A, 1 :=
      Finset.sum_congr rfl fun e he => by simp [hAS he, he]
    simp [hc]
  have h3 : ∑ e ∈ S \ A, (if e ∈ S then if e ∈ A then (1 : ℕ) else 3 else 2) =
      3 * (S.card - A.card) := by
    have hc : ∑ e ∈ S \ A, (if e ∈ S then if e ∈ A then (1 : ℕ) else 3 else 2) =
        ∑ _e ∈ S \ A, 3 := Finset.sum_congr rfl fun e he => by
      have he' := Finset.mem_sdiff.mp he; simp [he'.1, he'.2]
    rw [hc, Finset.sum_const, smul_eq_mul, hSA_card, mul_comm]
  conv_lhs => rw [hI_eq, Finset.sum_union hdisj, Finset.sum_union hdisjA]
  rw [h1, h2, h3]; omega

private lemma target_one_count_spec {d m αv : ℕ} (hmd : m ≤ d)
    (hα : (αv : ℤ) = 2 * (d : ℤ) - 1 ∨ (αv : ℤ) = 2 * (d : ℤ) ∨ (αv : ℤ) = 2 * (d : ℤ) + 1)
    (hodd : Odd m ↔ αv ≠ 2 * d) :
    ∃ a : ℕ, a ≤ m ∧ 2 * (d - m) + a + 3 * (m - a) = αv ∧
      (αv = 2 * d + 1 → a < m) ∧ (αv ≠ 2 * d + 1 → 1 ≤ m → 1 ≤ a) ∧
      (2 ≤ m → 1 ≤ a ∧ a < m) := by
  rcases hα with h | h | h
  · obtain ⟨k, rfl⟩ := hodd.mpr (by omega)
    exact ⟨k + 1, by omega, by omega, fun _ => by omega, fun _ _ => by omega,
      fun _ => ⟨by omega, by omega⟩⟩
  · obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp (mt hodd.mp (by omega))
    exact ⟨k, by omega, by omega, fun _ => by omega, fun _ _ => by omega,
      fun _ => ⟨by omega, by omega⟩⟩
  · obtain ⟨k, rfl⟩ := hodd.mpr (by omega)
    exact ⟨k, by omega, by omega, fun _ => by omega, fun _ _ => by omega,
      fun _ => ⟨by omega, by omega⟩⟩

private lemma subset_avoid_or_include {β : Type*} [DecidableEq β]
    {S : Finset β} {d αv a : ℕ} (ha_le : a ≤ S.card)
    (ha_top : αv = 2 * d + 1 → a < S.card)
    (ha_bot : αv ≠ 2 * d + 1 → 1 ≤ S.card → 1 ≤ a) (x : β) :
    ∃ A : Finset β, A ⊆ S ∧ A.card = a ∧
      (x ∈ S → if αv = 2 * d + 1 then x ∉ A else x ∈ A) := by
  by_cases hxS : x ∈ S
  · have hm1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hxS⟩
    by_cases htop : αv = 2 * d + 1
    · have halt : a ≤ (S.erase x).card := by
        have := ha_top htop; rw [Finset.card_erase_of_mem hxS]; omega
      obtain ⟨A, hASe, hAc⟩ := Finset.exists_subset_card_eq halt
      refine ⟨A, hASe.trans (Finset.erase_subset _ _), hAc, fun _ => ?_⟩
      simp only [htop, ↓reduceIte]
      exact fun h => (Finset.mem_erase.mp (hASe h)).1 rfl
    · have ha1 : 1 ≤ a := ha_bot htop hm1
      have halt : a - 1 ≤ (S.erase x).card := by rw [Finset.card_erase_of_mem hxS]; omega
      obtain ⟨A', hA'Se, hA'c⟩ := Finset.exists_subset_card_eq halt
      have hxA' : x ∉ A' := fun h => (Finset.mem_erase.mp (hA'Se h)).1 rfl
      exact ⟨insert x A',
        Finset.insert_subset_iff.mpr ⟨hxS, hA'Se.trans (Finset.erase_subset _ _)⟩,
        by rw [Finset.card_insert_of_notMem hxA', hA'c]; omega, fun _ => by simp [htop]⟩
  · obtain ⟨A, hAS, hAc⟩ := Finset.exists_subset_card_eq ha_le
    exact ⟨A, hAS, hAc, fun h => False.elim (hxS h)⟩

end WeightingHelpers

end OneTwoThreePortLem5

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (B : Finset V)
    (hB : ∀ u v, G.Adj u v → (u ∈ B ↔ v ∉ B)) (α : V → ℕ)
    (hα : ∀ v ∈ B, (α v : ℤ) = 2 * (G.degree v : ℤ) - 1 ∨ (α v : ℤ) = 2 * (G.degree v : ℤ) ∨
      (α v : ℤ) = 2 * (G.degree v : ℤ) + 1)
    (R' : Finset V) (hR' : R' ⊆ Bᶜ) (hpar : Even (#R' + ∑ v ∈ B, α v))
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) (hk : 2 ≤ p.length) (ha : a ∈ B) (hb : b ∈ B) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧
      (∀ v ∈ Bᶜ \ R', Even (wdeg G ω v)) ∧
      (∀ v ∈ R', Odd (wdeg G ω v)) ∧
      (∀ v ∈ B, wdeg G ω v = α v) ∧
      -- (iv)
      (α a = 2 * G.degree a + 1 → ω s(p.getVert 0, p.getVert 1) ≠ 1) ∧
      (α a ≠ 2 * G.degree a + 1 → ω s(p.getVert 0, p.getVert 1) ≠ 3) ∧
      -- (v)
      (∀ j, 0 < j → j < p.length → p.getVert j ∈ B →
        ω s(p.getVert (j - 1), p.getVert j) + ω s(p.getVert j, p.getVert (j + 1)) ∈
          ({3, 4, 5} : Finset ℕ)) ∧
      -- (vi)
      (α b = 2 * G.degree b + 1 → ω s(p.getVert (p.length - 1), p.getVert p.length) ≠ 1) ∧
      (α b ≠ 2 * G.degree b + 1 → ω s(p.getVert (p.length - 1), p.getVert p.length) ≠ 3) := by
  classical
  -- Step 1: Build the parity-join edge set E₀ for V₀ = R' ∪ {v ∈ B | α v ≠ 2 deg v}
  let Bodd : Finset V := B.filter fun v => α v ≠ 2 * G.degree v
  let V₀ : Finset V := R' ∪ Bodd
  have hdisjRB : Disjoint R' Bodd := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    have hvB : v ∈ B := (Finset.mem_filter.mp hv2).1
    have hvBc : v ∈ Bᶜ := hR' hv1
    exact (Finset.mem_compl.mp hvBc) hvB
  have hV₀_even : Even #V₀ := by
    rw [Finset.card_union_of_disjoint hdisjRB]
    have hBodd_z2 : (#Bodd : ZMod 2) = ((∑ v ∈ B, α v : ℕ) : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hαv := hα v hv
      by_cases hne : α v = 2 * G.degree v
      · simp [hne, (by decide : (2 : ZMod 2) = 0)]
      · have hodd_α : Odd (α v) := by
          rcases hαv with h | h | h
          · exact ⟨G.degree v - 1, by omega⟩
          · exact absurd (by omega) hne
          · exact ⟨G.degree v, by omega⟩
        simp [hne, (ZMod.natCast_eq_one_iff_odd.mpr hodd_α).symm]
    rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_add, hBodd_z2, ← Nat.cast_add]
    exact ZMod.natCast_eq_zero_iff_even.mpr hpar
  obtain ⟨E₀, hE₀_sub, hE₀_odd⟩ := OneTwoThreePortLem5.exists_parity_edgeSet G hG V₀ hV₀_even
  -- Step 2: For each v ∈ B, let S v be the neighbors w of v with s(v, w) ∈ E₀
  let S : V → Finset V := fun v => (G.neighborFinset v).filter fun w => s(v, w) ∈ E₀
  have hS_sub : ∀ v, S v ⊆ G.neighborFinset v := fun v => Finset.filter_subset _ _
  have hS_odd_B : ∀ v ∈ B, Odd #(S v) ↔ α v ≠ 2 * G.degree v := by
    intro v hvB
    have h := hE₀_odd v
    change Odd #(S v) ↔ v ∈ R' ∪ Bodd at h
    rw [h, Finset.mem_union]
    refine ⟨?_, fun hne => Or.inr (Finset.mem_filter.mpr ⟨hvB, hne⟩)⟩
    rintro (hvR' | hvBo)
    · exact absurd hvB (Finset.mem_compl.mp (hR' hvR'))
    · exact (Finset.mem_filter.mp hvBo).2
  have hab : a ≠ b := fun h => by
    have h0 : (0 : ℕ) = p.length := hp.getVert_injOn (by simp) (by simp) (by simpa using h)
    omega
  have hp0 : p.getVert 0 = a := p.getVert_zero
  have hpl : p.getVert p.length = b := p.getVert_length
  have hadj_start : G.Adj a (p.getVert 1) := by
    have h := p.adj_getVert_succ (i := 0) (by omega)
    simpa [hp0] using h
  have hadj_end : G.Adj (p.getVert (p.length - 1)) b := by
    have h := p.adj_getVert_succ (i := p.length - 1) (by omega)
    have hsub : p.length - 1 + 1 = p.length := by omega
    simpa [hsub, hpl] using h
  -- Step 3: For each v ∈ B, choose A v ⊆ S v meeting target α v and path constraints
  have hchoice : ∀ v ∈ B,
      ∃ A : Finset V, A ⊆ S v ∧
        2 * (G.degree v - #(S v)) + #A + 3 * (#(S v) - #A) = α v ∧
        (v = a → p.getVert 1 ∈ S v →
          if α a = 2 * G.degree a + 1 then p.getVert 1 ∉ A else p.getVert 1 ∈ A) ∧
        (v = b → p.getVert (p.length - 1) ∈ S v →
          if α b = 2 * G.degree b + 1 then p.getVert (p.length - 1) ∉ A
          else p.getVert (p.length - 1) ∈ A) ∧
        (∀ j, 0 < j → j < p.length → p.getVert j = v →
          p.getVert (j - 1) ∈ S v → p.getVert (j + 1) ∈ S v →
          p.getVert (j - 1) ∈ A ∧ p.getVert (j + 1) ∉ A) := by
    intro v hvB
    have hmd : #(S v) ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (hS_sub v)
    obtain ⟨k, hk_le, hk_sum, hk_top, hk_bot, hk_both⟩ :=
      OneTwoThreePortLem5.target_one_count_spec hmd (hα v hvB) (hS_odd_B v hvB)
    by_cases hva : v = a
    · subst hva
      have hnot_int : ∀ j, 0 < j → j < p.length → p.getVert j ≠ v := fun j hj0 hjl heq => by
        have h0 : j = 0 := hp.getVert_injOn (by simp; omega) (by simp) (by rw [heq, hp0])
        omega
      obtain ⟨A, hAS, hAc, hspec⟩ :=
        OneTwoThreePortLem5.subset_avoid_or_include (d := G.degree v) hk_le hk_top hk_bot (p.getVert 1)
      exact ⟨A, hAS, by rw [hAc]; exact hk_sum, fun _ => hspec, fun hbad _ => absurd hbad hab,
        fun j hj0 hjl hjv _ _ => absurd hjv (hnot_int j hj0 hjl)⟩
    · by_cases hvb : v = b
      · subst hvb
        have hnot_int : ∀ j, 0 < j → j < p.length → p.getVert j ≠ v := fun j hj0 hjl heq => by
          have hl : j = p.length := hp.getVert_injOn (by simp; omega) (by simp) (by rw [heq, hpl])
          omega
        obtain ⟨A, hAS, hAc, hspec⟩ :=
          OneTwoThreePortLem5.subset_avoid_or_include (d := G.degree v) hk_le hk_top hk_bot
            (p.getVert (p.length - 1))
        exact ⟨A, hAS, by rw [hAc]; exact hk_sum, fun hbad _ => absurd hbad hva, fun _ => hspec,
          fun j hj0 hjl hjv _ _ => absurd hjv (hnot_int j hj0 hjl)⟩
      · by_cases hex : ∃ j, 0 < j ∧ j < p.length ∧ p.getVert j = v
        · obtain ⟨j, hj0, hjl, hjv⟩ := hex
          have hj_uniq : ∀ j', 0 < j' → j' < p.length → p.getVert j' = v → j' = j :=
            fun j' hj'0 hj'l hj'v => hp.getVert_injOn (by simp; omega) (by simp; omega)
              (hj'v.trans hjv.symm)
          let x₁ : V := p.getVert (j - 1)
          let x₂ : V := p.getVert (j + 1)
          have hx₁₂ : x₁ ≠ x₂ := fun h => by
            have := hp.getVert_injOn (by simp; omega) (by simp; omega) h
            omega
          by_cases hmem12 : x₁ ∈ S v ∧ x₂ ∈ S v
          · have hm2 : 2 ≤ #(S v) := by
              have hsub : ({x₁, x₂} : Finset V) ⊆ S v := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> tauto
              have hpair : #({x₁, x₂} : Finset V) = 2 := Finset.card_pair hx₁₂
              exact hpair ▸ Finset.card_mono hsub
            obtain ⟨hk1, hk_lt⟩ := hk_both hm2
            have halt : k - 1 ≤ #(((S v).erase x₁).erase x₂) := by
              have hx₂_mem : x₂ ∈ (S v).erase x₁ := Finset.mem_erase.mpr ⟨hx₁₂.symm, hmem12.2⟩
              rw [Finset.card_erase_of_mem hx₂_mem, Finset.card_erase_of_mem hmem12.1]; omega
            obtain ⟨A', hA'S, hA'c⟩ := Finset.exists_subset_card_eq halt
            have hx₁A' : x₁ ∉ A' := fun h =>
              (Finset.mem_erase.mp (Finset.erase_subset _ _ (hA'S h))).1 rfl
            have hx₂A' : x₂ ∉ A' := fun h => (Finset.mem_erase.mp (hA'S h)).1 rfl
            let A : Finset V := insert x₁ A'
            have hAS : A ⊆ S v := Finset.insert_subset_iff.mpr
              ⟨hmem12.1, hA'S.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))⟩
            have hAc : #A = k := by rw [Finset.card_insert_of_notMem hx₁A', hA'c]; omega
            refine ⟨A, hAS, by rw [hAc]; exact hk_sum, fun hbad _ => absurd hbad hva,
              fun hbad _ => absurd hbad hvb, fun j' hj'0 hj'l hj'v _ _ => ?_⟩
            obtain rfl := hj_uniq j' hj'0 hj'l hj'v
            refine ⟨Finset.mem_insert_self x₁ A', ?_⟩
            rw [Finset.mem_insert]
            rintro (h | h)
            · exact hx₁₂ h.symm
            · exact hx₂A' h
          · obtain ⟨A, hAS, hAc⟩ := Finset.exists_subset_card_eq hk_le
            refine ⟨A, hAS, by rw [hAc]; exact hk_sum, fun hbad _ => absurd hbad hva,
              fun hbad _ => absurd hbad hvb, fun j' hj'0 hj'l hj'v h1 h2 => ?_⟩
            obtain rfl := hj_uniq j' hj'0 hj'l hj'v
            exact False.elim (hmem12 ⟨h1, h2⟩)
        · obtain ⟨A, hAS, hAc⟩ := Finset.exists_subset_card_eq hk_le
          exact ⟨A, hAS, by rw [hAc]; exact hk_sum, fun hbad _ => absurd hbad hva,
            fun hbad _ => absurd hbad hvb,
            fun j hj0 hjl hjv _ _ => False.elim (hex ⟨j, hj0, hjl, hjv⟩)⟩
  let A_of : V → Finset V := fun v => if hv : v ∈ B then Classical.choose (hchoice v hv) else ∅
  have hA_eq : ∀ v (hv : v ∈ B), A_of v = Classical.choose (hchoice v hv) := fun v hv => by
    simp [A_of, hv]
  -- Step 4: Define ω : Sym2 V → ℕ symmetrically via Sym2.lift
  let wPair : V → V → ℕ := fun u w =>
    if s(u, w) ∈ E₀ then
      if u ∈ B then (if w ∈ A_of u then 1 else 3)
      else if w ∈ B then (if u ∈ A_of w then 1 else 3)
      else 2
    else 2
  have hwPair_symm : ∀ u w, wPair u w = wPair w u := fun u w => by
    dsimp only [wPair]
    rw [Sym2.eq_swap]
    by_cases hE : s(w, u) ∈ E₀
    · simp only [hE, ↓reduceIte]
      by_cases huB : u ∈ B <;> by_cases hwB : w ∈ B
      · -- Only possible if ¬G.Adj u w; wait: s(w,u) ∈ E₀ → G.Adj w u → contradiction!
        have hadj : G.Adj w u := G.mem_edgeSet.mp (hE₀_sub s(w, u) hE)
        exact absurd huB ((hB w u hadj).mp hwB)
      · simp [huB, hwB]
      · simp [huB, hwB]
      · simp [huB, hwB]
    · simp [hE]
  let ω : Sym2 V → ℕ := Sym2.lift ⟨wPair, hwPair_symm⟩
  have hω_eval_B : ∀ {v w : V}, v ∈ B → G.Adj v w →
      ω s(v, w) = if s(v, w) ∈ E₀ then (if w ∈ A_of v then 1 else 3) else 2 := by
    intro v w hvB hadj
    change wPair v w = _
    simp [wPair, hvB]
  have hω_odd_iff : ∀ {v w : V}, G.Adj v w → (Odd (ω s(v, w)) ↔ s(v, w) ∈ E₀) := by
    intro v w hadj
    change Odd (wPair v w) ↔ _
    dsimp only [wPair]
    by_cases hE : s(v, w) ∈ E₀
    · simp only [hE, ↓reduceIte, iff_true]
      by_cases hvB : v ∈ B
      · simp only [hvB, ↓reduceIte]; split_ifs <;> decide
      · have hwB : w ∈ B := by
          have := hB v w hadj; tauto
        simp only [hvB, hwB, ↓reduceIte]; split_ifs <;> decide
    · simp [hE]
  have hmod_wdeg : ∀ v : V, ((wdeg G ω v : ℕ) : ZMod 2) = (#(S v) : ZMod 2) := by
    intro v
    rw [wdeg, Finset.card_filter, Nat.cast_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    by_cases hE : s(v, w) ∈ E₀
    · simp only [hE, ↓reduceIte, Nat.cast_one]
      exact ZMod.natCast_eq_one_iff_odd.mpr ((hω_odd_iff hadj).mpr hE)
    · simp only [hE, ↓reduceIte, Nat.cast_zero]
      exact ZMod.natCast_eq_zero_iff_even.mpr
        (Nat.not_odd_iff_even.mp (mt (hω_odd_iff hadj).mp hE))
  refine ⟨ω, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsWeighting G 3 ω
    intro e he
    induction e using Sym2.ind with | _ u w =>
    change wPair u w ∈ Finset.Icc 1 3
    rw [Finset.mem_Icc]
    dsimp only [wPair]
    split_ifs <;> omega
  · -- Even on Bᶜ \ R'
    intro v hv
    rw [Finset.mem_sdiff] at hv
    rw [← ZMod.natCast_eq_zero_iff_even, hmod_wdeg v, ZMod.natCast_eq_zero_iff_even]
    have hnot : v ∉ V₀ := by
      rw [Finset.mem_union]
      rintro (h1 | h2)
      · exact hv.2 h1
      · exact (Finset.mem_compl.mp hv.1) (Finset.mem_filter.mp h2).1
    exact Nat.not_odd_iff_even.mp (mt (hE₀_odd v).mp hnot)
  · -- Odd on R'
    intro v hv
    rw [← ZMod.natCast_eq_one_iff_odd, hmod_wdeg v, ZMod.natCast_eq_one_iff_odd]
    exact (hE₀_odd v).mpr (Finset.mem_union_left _ hv)
  · -- Exact α on B
    intro v hvB
    rw [wdeg]
    have hsum : ∑ w ∈ G.neighborFinset v, ω s(v, w) =
        ∑ w ∈ G.neighborFinset v, if w ∈ S v then (if w ∈ A_of v then (1 : ℕ) else 3) else 2 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      rw [hω_eval_B hvB hadj]
      by_cases hE : s(v, w) ∈ E₀ <;> simp [S, hw, hE]
    have hspec := Classical.choose_spec (hchoice v hvB)
    rw [← hA_eq v hvB] at hspec
    rw [hsum, OneTwoThreePortLem5.finset_sum_weight_of_subset (hS_sub v) hspec.1,
      G.card_neighborFinset_eq_degree]
    exact hspec.2.1
  · -- (iv) a: α a = 2 deg a + 1 → ≠ 1
    intro hαa
    rw [hp0, hω_eval_B ha hadj_start]
    by_cases hE : s(a, p.getVert 1) ∈ E₀
    · have hmemS : p.getVert 1 ∈ S a :=
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a _).mpr hadj_start, hE⟩
      have hspec := (Classical.choose_spec (hchoice a ha)).2.2.1 rfl hmemS
      rw [← hA_eq a ha] at hspec
      simp only [hαa, ↓reduceIte] at hspec
      simp [hE, hspec]
    · simp [hE]
  · -- (iv) a: α a ≠ 2 deg a + 1 → ≠ 3
    intro hαa
    rw [hp0, hω_eval_B ha hadj_start]
    by_cases hE : s(a, p.getVert 1) ∈ E₀
    · have hmemS : p.getVert 1 ∈ S a :=
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a _).mpr hadj_start, hE⟩
      have hspec := (Classical.choose_spec (hchoice a ha)).2.2.1 rfl hmemS
      rw [← hA_eq a ha] at hspec
      simp only [hαa, ↓reduceIte] at hspec
      simp [hE, hspec]
    · simp [hE]
  · -- (v) internal vertices in B
    intro j hj0 hjl hjB
    have hprev : G.Adj (p.getVert (j - 1)) (p.getVert j) := by
      have h := p.adj_getVert_succ (i := j - 1) (by omega)
      rwa [Nat.sub_add_cancel hj0] at h
    have hnext : G.Adj (p.getVert j) (p.getVert (j + 1)) := p.adj_getVert_succ hjl
    rw [Sym2.eq_swap (a := p.getVert (j - 1)), hω_eval_B hjB hprev.symm, hω_eval_B hjB hnext]
    by_cases h1 : s(p.getVert j, p.getVert (j - 1)) ∈ E₀ <;>
      by_cases h2 : s(p.getVert j, p.getVert (j + 1)) ∈ E₀
    · have hm1 : p.getVert (j - 1) ∈ S (p.getVert j) :=
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hprev.symm, h1⟩
      have hm2 : p.getVert (j + 1) ∈ S (p.getVert j) :=
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hnext, h2⟩
      have hspec := (Classical.choose_spec (hchoice (p.getVert j) hjB)).2.2.2.2 j hj0 hjl rfl hm1 hm2
      rw [← hA_eq (p.getVert j) hjB] at hspec
      simp [h1, h2, hspec.1, hspec.2]
    · simp only [h1, h2, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      split_ifs <;> omega
    · simp only [h1, h2, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      split_ifs <;> omega
    · simp [h1, h2]
  · -- (vi) b: α b = 2 deg b + 1 → ≠ 1
    intro hαb
    rw [hpl, Sym2.eq_swap, hω_eval_B hb hadj_end.symm]
    by_cases hE : s(b, p.getVert (p.length - 1)) ∈ E₀
    · have hmemS : p.getVert (p.length - 1) ∈ S b :=
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset b _).mpr hadj_end.symm, hE⟩
      have hspec := (Classical.choose_spec (hchoice b hb)).2.2.2.1 rfl hmemS
      rw [← hA_eq b hb] at hspec
      simp only [hαb, ↓reduceIte] at hspec
      simp [hE, hspec]
    · simp [hE]
  · -- (vi) b: α b ≠ 2 deg b + 1 → ≠ 3
    intro hαb
    rw [hpl, Sym2.eq_swap, hω_eval_B hb hadj_end.symm]
    by_cases hE : s(b, p.getVert (p.length - 1)) ∈ E₀
    · have hmemS : p.getVert (p.length - 1) ∈ S b :=
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset b _).mpr hadj_end.symm, hE⟩
      have hspec := (Classical.choose_spec (hchoice b hb)).2.2.2.1 rfl hmemS
      rw [← hA_eq b hb] at hspec
      simp only [hαb, ↓reduceIte] at hspec
      simp [hE, hspec]
    · simp [hE]
