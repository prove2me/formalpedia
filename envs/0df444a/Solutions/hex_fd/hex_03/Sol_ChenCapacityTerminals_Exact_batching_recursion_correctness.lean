-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.batching_recursion_correctness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:47:12.996149+00:00
-- url     : https://prove2.me/submissions/79cde770-3ea6-4a5b-a8d3-5c1680d3f481

import Definitions.hex_1e.hex_e3.Def_ChenCapacityTerminals_Exact_BatchRecursion

set_option autoImplicit false

namespace ChenCapacityTerminals.Exact


theorem weight_eq_sum_pairs (H : Network) (A C : Finset ℕ) :
    weight H A C = ∑ a ∈ A, ∑ c ∈ C, weight H {a} {c} := by
  classical
  unfold weight
  induction H.arcs with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.mem_singleton, Finset.sum_add_distrib]
    congr 1
    by_cases h1 : e.tail ∈ A
    · by_cases h2 : e.head ∈ C
      · rw [if_pos ⟨h1, h2⟩, Finset.sum_eq_single e.tail]
        · rw [Finset.sum_eq_single e.head]
          · simp
          · intro c _ hc; simp [Ne.symm hc]
          · intro h; exact absurd h2 h
        · intro a _ ha
          apply Finset.sum_eq_zero; intro c _; simp [Ne.symm ha]
        · intro h; exact absurd h1 h
      · rw [if_neg (by tauto)]
        symm; apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro c hc
        rw [if_neg]; rintro ⟨-, rfl⟩; exact h2 hc
    · rw [if_neg (by tauto)]
      symm; apply Finset.sum_eq_zero; intro a ha; apply Finset.sum_eq_zero; intro c _
      rw [if_neg]; rintro ⟨rfl, -⟩; exact h1 ha

theorem weight_nonneg (H : Network) (hH : ∀ e ∈ H.arcs, 0 ≤ e.capacity) (A C : Finset ℕ) :
    0 ≤ weight H A C := by
  unfold weight
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  split_ifs
  · exact hH e he
  · exact le_refl 0

theorem list_sum_map_filter {α : Type} (l : List α) (p : α → Bool) (g : α → ℝ) :
    ((l.filter p).map g).sum = (l.map fun x => if p x then g x else 0).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x
    · simp [List.filter_cons, hx, ih]
    · simp [List.filter_cons, hx, ih]

theorem cut_coalesce (H : Network) (r : ℕ) (X : Finset ℕ)
    (hcap : ∀ e ∈ H.arcs, 0 ≤ e.capacity) (hX : X ⊆ H.vertices) (hr : r ∉ X) :
    cut (coalesce H r) X = weight H (H.vertices \ X) X := by
  classical
  unfold cut coalesce
  simp only
  rw [weight_eq_sum_pairs H]
  unfold weight
  rw [List.map_map, list_sum_map_filter, Finset.sum_map_toList, ← Finset.sum_product']
  rw [show (H.vertices \ X) ×ˢ X = ((H.vertices ×ˢ H.vertices).filter
      fun p => p.1 ∈ H.vertices \ X ∧ p.2 ∈ X) by
    ext p; simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, hX h3⟩, ⟨h1, h2⟩, h3⟩
    · rintro ⟨-, h, h3⟩; exact ⟨h, h3⟩]
  rw [Finset.sum_filter]
  apply Finset.sum_congr (by rfl)
  intro p hp
  simp only [Function.comp_apply]
  have hw := weight_nonneg H hcap {p.1} {p.2}
  unfold weight at hw
  generalize (List.map (fun e => if e.tail ∈ ({p.1} : Finset ℕ) ∧
        e.head ∈ ({p.2} : Finset ℕ) then e.capacity else 0) H.arcs).sum = w at hw ⊢
  by_cases hin : p.1 ∈ H.vertices \ X ∧ p.2 ∈ X
  · have hne : p.1 ≠ p.2 := by
      intro h; rw [Finset.mem_sdiff] at hin; exact hin.1.2 (h ▸ hin.2)
    have hr2 : p.2 ≠ r := by rintro h; exact hr (h ▸ hin.2)
    rw [if_pos hin]
    by_cases hpos : 0 < w
    · rw [if_pos (by simp [hne, hr2, hpos])]
    · rw [if_neg (by simp [hpos])]; linarith
  · rw [if_neg hin]; split_ifs <;> rfl

theorem restrict_cut_eq (G : Network) (r : ℕ) (S X : Finset ℕ) (hG : G.Valid)
    (hr : r ∉ S) (hX : X ⊆ S) : cut (restrict G r S) X = cut G X := by
  classical
  unfold restrict
  have hrX : r ∉ X := fun h => hr (hX h)
  rw [cut_coalesce _ r X ?_ ?_ hrX]
  · unfold cut weight
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    intro e he
    obtain ⟨ht, -, -⟩ := hG e he
    simp only [Function.comp_apply]
    have h1 : ((if e.head ∈ S then e.head else r) ∈ X) ↔ e.head ∈ X := by
      split_ifs with h
      · rfl
      · exact ⟨fun h' => absurd h' hrX, fun h' => absurd (hX h') h⟩
    have h2 : ((if e.tail ∈ S then e.tail else r) ∈ insert r S \ X) ↔ e.tail ∈ G.vertices \ X := by
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      split_ifs with h
      · exact ⟨fun h' => ⟨ht, h'.2⟩, fun h' => ⟨Or.inr h, h'.2⟩⟩
      · exact ⟨fun _ => ⟨ht, fun h' => h (hX h')⟩, fun _ => ⟨Or.inl rfl, hrX⟩⟩
    simp only [h1, h2]
  · intro e he
    simp only [List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact (hG e' he').2.2
  · intro x hx; exact Finset.mem_insert_of_mem (hX hx)


section BRpart
open Classical


theorem BR_list_filter_length {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.toList.filter (fun x => decide (p x))).length = (s.filter p).card := by
  have hnd : (s.toList.filter (fun x => decide (p x))).Nodup := (Finset.nodup_toList s).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x; simp

example (G : Network) (r : ℕ) : (coalesce G r).vertices = G.vertices := rfl

theorem BR_coalesce_indegree (H : Network) (r v : ℕ) :
    indegree (coalesce H r) v = ((H.vertices ×ˢ H.vertices).filter
      (fun p => (p.1 ≠ p.2 ∧ p.2 ≠ r ∧ 0 < weight H {p.1} {p.2}) ∧ p.2 = v)).card := by
  unfold indegree coalesce
  simp only [List.filter_map, List.length_map, List.filter_filter]
  rw [← BR_list_filter_length]
  congr 1
  apply List.filter_congr
  intro x _
  simp [Function.comp, Bool.and_comm]

theorem BR_coalesce_length (H : Network) (r : ℕ) :
    (coalesce H r).arcs.length = ((H.vertices ×ˢ H.vertices).filter
      (fun p => p.1 ≠ p.2 ∧ p.2 ≠ r ∧ 0 < weight H {p.1} {p.2})).card := by
  unfold coalesce
  simp only [List.length_map]
  rw [← BR_list_filter_length]
  rfl


/-- The network before coalescing in `restrict`. -/
def BRpre (G : Network) (r : ℕ) (C : Finset ℕ) : Network :=
  ⟨insert r C, G.arcs.map fun e =>
    ⟨if e.tail ∈ C then e.tail else r, if e.head ∈ C then e.head else r, e.capacity⟩⟩

theorem BR_restrict_eq (G : Network) (r : ℕ) (C : Finset ℕ) :
    restrict G r C = coalesce (BRpre G r C) r := rfl

theorem BR_pos_weight (G : Network) (r : ℕ) (C : Finset ℕ) (hr : r ∉ C) (a v : ℕ) (hv : v ∈ C)
    (h : 0 < weight (BRpre G r C) {a} {v}) :
    ∃ e ∈ G.arcs, e.head = v ∧ (if e.tail ∈ C then e.tail else r) = a := by
  by_contra hne
  push Not at hne
  have : weight (BRpre G r C) {a} {v} = 0 := by
    unfold weight BRpre
    simp only [List.map_map]
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map, Function.comp] at hx
    obtain ⟨e, he, rfl⟩ := hx
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rw [Finset.mem_singleton] at h1 h2
    have hev : e.head = v := by
      by_cases hh : e.head ∈ C
      · simpa [hh] using h2
      · simp only [hh, if_false] at h2
        exact absurd (h2 ▸ hv) hr
    exact hne e he hev h1
  linarith

theorem BR_restrict_indegree (G : Network) (r : ℕ) (C : Finset ℕ) (hr : r ∉ C) (v : ℕ)
    (hv : v ∈ C) : indegree (restrict G r C) v ≤ indegree G v := by
  rw [BR_restrict_eq, BR_coalesce_indegree]
  have h2 : ((G.arcs.filter fun e => e.head = v).map
      (fun e => if e.tail ∈ C then e.tail else r)).toFinset.card ≤ indegree G v := by
    unfold indegree
    exact (List.toFinset_card_le _).trans (by simp)
  refine le_trans ?_ h2
  apply Finset.card_le_card_of_injOn (fun p => p.1)
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hp
    obtain ⟨⟨_, _, hw⟩, hpv⟩ := hp.2
    rw [hpv] at hw
    obtain ⟨e, he, hev, het⟩ := BR_pos_weight G r C hr p.1 v hv hw
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    exact ⟨e, List.mem_filter.2 ⟨he, by simpa using hev⟩, het⟩
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hp hq
    exact Prod.ext hpq (hp.2.2.trans hq.2.2.symm)

theorem BR_restrict_length (G : Network) (r : ℕ) (C : Finset ℕ) (hr : r ∉ C) :
    (restrict G r C).arcs.length ≤ ∑ v ∈ C, indegree G v := by
  rw [BR_restrict_eq, BR_coalesce_length]
  set s := (BRpre G r C).vertices ×ˢ (BRpre G r C).vertices
  set P : ℕ × ℕ → Prop := fun p => p.1 ≠ p.2 ∧ p.2 ≠ r ∧ 0 < weight (BRpre G r C) {p.1} {p.2}
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := C)]
  · apply Finset.sum_le_sum
    intro v hv
    have := BR_restrict_indegree G r C hr v hv
    rw [BR_restrict_eq, BR_coalesce_indegree] at this
    rw [Finset.filter_filter]
    exact this
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    rw [Finset.mem_coe]
    have h1 := (Finset.mem_product.1 hp.1).2
    simp only [BRpre, Finset.mem_insert] at h1
    rcases h1 with h | h
    · exact absurd h hp.2.2.1
    · exact h

theorem BR_restrict_valid (G : Network) (r : ℕ) (C : Finset ℕ) (hG : G.Valid) :
    (restrict G r C).Valid := by
  intro e he
  rw [BR_restrict_eq] at he
  unfold coalesce at he
  simp only [List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_product] at he
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := he
  have hp' := Finset.mem_product.1 hp
  refine ⟨hp'.1, hp'.2, ?_⟩
  unfold weight BRpre
  apply List.sum_nonneg
  intro x hx
  simp only [List.map_map, List.mem_map, Function.comp] at hx
  obtain ⟨e, he, rfl⟩ := hx
  have := (hG e he).2.2
  split_ifs <;> simp [this]

theorem BR_restrict_vertices (G : Network) (r : ℕ) (C : Finset ℕ) :
    (restrict G r C).vertices = insert r C := rfl

end BRpart

section BRpart2
open Classical

theorem BR_restrict_size (G : Network) (r : ℕ) (C : Finset ℕ) (b : ℕ → ℕ) (hr : r ∉ C)
    (hb : ∀ v ∈ C, 1 + indegree G v ≤ b v) :
    (restrict G r C).size ≤ 1 + mass b C := by
  unfold Network.size
  rw [BR_restrict_vertices]
  have h1 := Finset.card_insert_le r C
  have h2 := BR_restrict_length G r C hr
  have h3 : C.card + ∑ v ∈ C, indegree G v ≤ mass b C := by
    unfold mass
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hb
  omega

theorem BR_fresh (G : Network) : batchFresh G ∉ G.vertices := by
  intro h
  have : batchFresh G ≤ G.vertices.sup id := Finset.le_sup (f := id) h
  unfold batchFresh at this
  omega

theorem BR_left_card (J : Finset ℕ) : (batchLeft J).card = J.card / 2 := by
  unfold batchLeft
  rw [List.toFinset_card_of_nodup ((Finset.nodup_toList J).sublist (List.take_sublist _ _))]
  simp only [List.length_take, Finset.length_toList]
  omega

theorem BR_right_card (J : Finset ℕ) : (batchRight J).card = J.card - J.card / 2 := by
  unfold batchRight
  rw [List.toFinset_card_of_nodup ((Finset.nodup_toList J).sublist (List.drop_sublist _ _))]
  simp only [List.length_drop, Finset.length_toList]

theorem BR_left_sub (J : Finset ℕ) : batchLeft J ⊆ J := by
  intro x hx
  unfold batchLeft at hx
  rw [List.mem_toFinset] at hx
  exact Finset.mem_toList.1 (List.mem_of_mem_take hx)

theorem BR_right_sub (J : Finset ℕ) : batchRight J ⊆ J := by
  intro x hx
  unfold batchRight at hx
  rw [List.mem_toFinset] at hx
  exact Finset.mem_toList.1 (List.mem_of_mem_drop hx)

theorem BR_clog_half (c x : ℕ) (hc : 2 ≤ c) (hx : x ≤ c - c / 2) :
    Nat.clog 2 x + 1 ≤ Nat.clog 2 c := by
  have hK := Nat.le_pow_clog (by norm_num : 1 < 2) c
  have hpos := Nat.clog_pos (by norm_num : 1 < 2) (by omega : 1 < c)
  set K := Nat.clog 2 c
  obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [hK'] at hK ⊢
  have : x ≤ 2 ^ K' := by rw [pow_succ] at hK; omega
  have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2 this
  omega

theorem BR_enc_size (G : Network) (J : Finset ℕ) (U : ℝ) :
    (enclosureNetwork G J U (batchFresh G)).size = G.size + 1 + J.card := by
  unfold enclosureNetwork Network.size
  simp only [List.length_append, List.length_map, Finset.length_toList]
  rw [Finset.card_insert_of_notMem (BR_fresh G)]
  ring

theorem BR_calls (hgroup : TerminalGroupProperty) (O : ExactQuery → ExactAnswer)
    (hO : LawfulExactOracle O) (r : ℕ) (b : ℕ → ℕ) (U η : ℝ) (hU : 0 < U) (hη : 0 < η) :
    ∀ c : ℕ, ∀ (G : Network) (J : Finset ℕ), J.card = c → G.Valid → r ∈ G.vertices →
      J ⊆ G.vertices \ {r} → (∀ v ∈ G.vertices \ {r}, 1 + indegree G v ≤ b v) →
      Conditioned G r b η → ∃ trace, BatchCalls O G r J U trace ∧
        (exactVolume trace : ℝ) ≤ 2 * ((G.size : ℝ) + 1) +
          (5 + 2 * (U / η)) * c * (Nat.clog 2 c : ℝ) + c := by
  have hK : 0 ≤ U / η := (div_pos hU hη).le
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro G J hJc hG hr hJ hb hcond
  have hs0 : (0 : ℝ) ≤ G.size := Nat.cast_nonneg _
  rcases Nat.lt_or_ge c 2 with hc | hc
  · interval_cases c
    · rw [Finset.card_eq_zero] at hJc
      subst hJc
      refine ⟨[], BatchCalls.empty G r U, ?_⟩
      simp [exactVolume]; linarith
    · obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 hJc
      refine ⟨_, BatchCalls.singleton G r t U, ?_⟩
      simp [exactVolume, Nat.clog_one_right]; linarith
  -- split case
  have child : ∀ H : Finset ℕ, H ⊆ J → 1 ≤ H.card → H.card ≤ c - c / 2 →
      ∃ tr, BatchCalls O (restrict G r (batchEnclosure O G r H U)) r
        (H ∩ batchEnclosure O G r H U) U tr ∧
        (exactVolume tr : ℝ) ≤ (5 + 2 * (U / η)) *
          ((H ∩ batchEnclosure O G r H U).card : ℝ) * (Nat.clog 2 c : ℝ) := by
    intro H hHJ hH1 hHc
    set B := batchEnclosure O G r H U with hBdef
    have hHne : H.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨h1, -, -, h4⟩ := hgroup G r H U b hG hr (hHJ.trans hJ) hHne hU hb
    have hEnc : Enclosure G r H U B := h4 O hO (batchFresh G) (BR_fresh G)
    have hBV : B ⊆ G.vertices \ {r} := hEnc.1
    have hrB : r ∉ B := fun h => by simpa using hBV h
    have hmass : (mass b B : ℝ) ≤ U / η * (H ∩ B).card := (h1 B hEnc).2.2.2 η hη hcond
    rcases Nat.eq_zero_or_pos (H ∩ B).card with h0 | hpos
    · rw [Finset.card_eq_zero] at h0
      rw [h0]
      exact ⟨[], BatchCalls.empty _ r U, by simp [exactVolume]⟩
    have hlt : (H ∩ B).card < c := by
      have := Finset.card_le_card (Finset.inter_subset_left : H ∩ B ⊆ H); omega
    have hbB : ∀ v ∈ B, 1 + indegree G v ≤ b v := fun v hv => hb v (hBV hv)
    obtain ⟨tr, htr, hvol⟩ := ih _ hlt (restrict G r B) (H ∩ B) rfl
      (BR_restrict_valid G r B hG) (by rw [BR_restrict_vertices]; exact Finset.mem_insert_self _ _)
      (by
        intro x hx
        have hxB := (Finset.mem_inter.1 hx).2
        rw [BR_restrict_vertices, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨Finset.mem_insert_of_mem hxB, fun h => hrB (h ▸ hxB)⟩)
      (by
        intro v hv
        rw [BR_restrict_vertices, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hv
        have hvB : v ∈ B := hv.1.resolve_left hv.2
        have := BR_restrict_indegree G r B hrB v hvB
        have := hbB v hvB
        omega)
      (by
        intro X hX
        have hXB : X ⊆ B := by
          intro x hx
          have := hX hx
          rw [BR_restrict_vertices, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at this
          exact this.1.resolve_left this.2
        rw [restrict_cut_eq G r B X hG hrB hXB]
        exact hcond X (hXB.trans hBV))
    refine ⟨tr, htr, ?_⟩
    have hsize : ((restrict G r B).size : ℝ) ≤ 1 + U / η * (H ∩ B).card := by
      have := BR_restrict_size G r B b hrB hbB
      have : ((restrict G r B).size : ℝ) ≤ 1 + (mass b B : ℝ) := by exact_mod_cast this
      linarith
    have hcl := BR_clog_half c (H ∩ B).card hc
      (le_trans (Finset.card_le_card Finset.inter_subset_left) hHc)
    have hcl' : (Nat.clog 2 (H ∩ B).card : ℝ) ≤ (Nat.clog 2 c : ℝ) - 1 := by
      have : ((Nat.clog 2 (H ∩ B).card + 1 : ℕ) : ℝ) ≤ (Nat.clog 2 c : ℝ) := by exact_mod_cast hcl
      push_cast at this; linarith
    set j : ℝ := ((H ∩ B).card : ℝ)
    set A : ℝ := 5 + 2 * (U / η)
    have hj1 : (1 : ℝ) ≤ j := by simp only [j]; exact_mod_cast hpos
    have hA : 0 ≤ A * j := by positivity
    have e1 : A * j * (Nat.clog 2 (H ∩ B).card : ℝ) ≤ A * j * ((Nat.clog 2 c : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hcl' hA
    nlinarith
  have hlc := BR_left_card J
  have hrc := BR_right_card J
  obtain ⟨tl, htl, hvl⟩ := child (batchLeft J) (BR_left_sub J) (by omega) (by omega)
  obtain ⟨tr, htr, hvr⟩ := child (batchRight J) (BR_right_sub J) (by omega) (by omega)
  refine ⟨_, BatchCalls.split G r J U (by omega) tl tr htl htr, ?_⟩
  have hvol : (exactVolume ([⟨enclosureNetwork G (batchLeft J) U (batchFresh G), r, batchFresh G⟩,
      ⟨enclosureNetwork G (batchRight J) U (batchFresh G), r, batchFresh G⟩] ++ tl ++ tr) : ℝ) =
      ((G.size + 1 + (batchLeft J).card : ℕ) : ℝ) + ((G.size + 1 + (batchRight J).card : ℕ) : ℝ) +
        exactVolume tl + exactVolume tr := by
    unfold exactVolume
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, BR_enc_size]
    push_cast; ring
  rw [hvol]
  have hcl : ((batchLeft J) ∩ batchEnclosure O G r (batchLeft J) U).card + ((batchRight J) ∩ batchEnclosure O G r (batchRight J) U).card ≤ c := by
    have := Finset.card_le_card (Finset.inter_subset_left : (batchLeft J) ∩ batchEnclosure O G r (batchLeft J) U ⊆ (batchLeft J))
    have := Finset.card_le_card (Finset.inter_subset_left : (batchRight J) ∩ batchEnclosure O G r (batchRight J) U ⊆ (batchRight J))
    omega
  have hclR : (((batchLeft J) ∩ batchEnclosure O G r (batchLeft J) U).card : ℝ) +
      (((batchRight J) ∩ batchEnclosure O G r (batchRight J) U).card : ℝ) ≤ c := by exact_mod_cast hcl
  have hJ2 : (((batchLeft J).card : ℕ) : ℝ) + (((batchRight J).card : ℕ) : ℝ) = c := by
    have : (batchLeft J).card + (batchRight J).card = c := by omega
    exact_mod_cast this
  have hA : 0 ≤ (5 + 2 * (U / η)) * (Nat.clog 2 c : ℝ) := by positivity
  push_cast
  nlinarith

end BRpart2

section BRpart3
open Classical

theorem BR_clog_log (c : ℕ) (hc : 1 ≤ c) :
    (Nat.clog 2 c : ℝ) ≤ 2 * (1 + Real.log c) := by
  rcases Nat.lt_or_ge c 2 with h | h
  · have : c = 1 := by omega
    subst this; simp [Nat.clog_one_right]
  · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < c)
    have h2 : ((2 : ℕ) ^ (Nat.clog 2 c - 1) : ℝ) < (c : ℝ) := by exact_mod_cast h1
    have hpos := Nat.clog_pos (by norm_num : 1 < 2) (by omega : 1 < c)
    have h3 := Real.log_lt_log (by positivity) h2
    rw [Real.log_pow] at h3
    have hl2 := Real.log_two_gt_d9
    have hk : ((Nat.clog 2 c - 1 : ℕ) : ℝ) = (Nat.clog 2 c : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hk] at h3
    push_cast at h3
    have hlc : 0 ≤ Real.log c := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))
    nlinarith

theorem BR_exists_opt (G : Network) (r t : ℕ) (ht : t ∈ G.vertices) (htr : t ≠ r) :
    ∃ X, OptimalPair G r t X := by
  have hne : (G.vertices.powerset.filter (PairSide G r t)).Nonempty :=
    ⟨{t}, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (by simpa using ht),
      ⟨⟨by simpa using ht, Finset.singleton_nonempty t, by simpa using htr.symm⟩,
        Finset.mem_singleton_self t⟩⟩⟩
  obtain ⟨X, hX, hmin⟩ := Finset.exists_min_image _ (cut G) hne
  refine ⟨X, (Finset.mem_filter.1 hX).2, fun Y hY => hmin Y ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hY.1.1, hY⟩

theorem BR_output (G : Network) (r : ℕ) (J : Finset ℕ) (U : ℝ)
    (hV : G.vertices = Finset.range G.vertices.card) (hJ : J ⊆ G.vertices \ {r}) :
    ∃ out, batchingOutput G r J U out := by
  set n := G.vertices.card with hn
  have hJV : ∀ t ∈ J, t ∈ G.vertices ∧ t ≠ r := fun t ht => by
    have := hJ ht; simp only [Finset.mem_sdiff, Finset.mem_singleton] at this; exact this
  have hex : ∀ t, ∃ X, t ∈ J → OptimalPair G r t X := by
    intro t
    by_cases ht : t ∈ J
    · obtain ⟨X, hX⟩ := BR_exists_opt G r t (hJV t ht).1 (hJV t ht).2
      exact ⟨X, fun _ => hX⟩
    · exact ⟨∅, fun h => absurd h ht⟩
  choose opt hopt using hex
  have hwin : ∃ Xw : Finset ℕ, (∃ t ∈ J, ∃ X, PairSide G r t X ∧ cut G X < U) →
      (∃ t ∈ J, PairSide G r t Xw) ∧ ∀ t ∈ J, ∀ Y, PairSide G r t Y → cut G Xw ≤ cut G Y := by
    by_cases h : ∃ t ∈ J, ∃ X, PairSide G r t X ∧ cut G X < U
    · obtain ⟨t0, ht0, X0, hX0, -⟩ := h
      set S := J.biUnion (fun t => G.vertices.powerset.filter (PairSide G r t))
      have hmemS : ∀ t ∈ J, ∀ Y, PairSide G r t Y → Y ∈ S := fun t ht Y hY =>
        Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hY.1.1, hY⟩⟩
      obtain ⟨Xw, hXw, hmin⟩ := Finset.exists_min_image S (cut G) ⟨X0, hmemS t0 ht0 X0 hX0⟩
      refine ⟨Xw, fun _ => ⟨?_, fun t ht Y hY => hmin Y (hmemS t ht Y hY)⟩⟩
      obtain ⟨t, ht, hX⟩ := Finset.mem_biUnion.1 hXw
      exact ⟨t, ht, (Finset.mem_filter.1 hX).2⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  obtain ⟨Xw, hXw⟩ := hwin
  let out : ExactMemory :=
    ⟨fun a => if a < n then (if a.toNat ∈ J ∧ cut G (opt a.toNat) < U then 1 else 0)
      else (if a.toNat - n ∈ Xw then 1 else 0),
     fun a => cut G (opt a.toNat)⟩
  refine ⟨out, ?_, ?_⟩
  · intro t ht
    have htn : t < n := by
      have := (hJV t ht).1; rw [hV] at this; simpa using this
    have hint : out.integer (t : ℕ) = if t ∈ J ∧ cut G (opt t) < U then 1 else 0 := by
      show (if ((t : ℕ) : ℤ) < n then _ else _) = _
      rw [if_pos (by exact_mod_cast htn)]
      simp
    have hcap : out.capacity (t : ℕ) = cut G (opt t) := by
      show cut G (opt ((t : ℕ) : ℤ).toNat) = _
      simp
    by_cases hlt : cut G (opt t) < U
    · left
      refine ⟨by rw [hint, if_pos ⟨ht, hlt⟩], opt t, hopt t ht, hcap.symm, hlt⟩
    · right
      refine ⟨by rw [hint, if_neg (fun h => hlt h.2)], fun X hX => ?_⟩
      push Not at hlt
      exact hlt.trans ((hopt t ht).2 X hX)
  · intro h
    obtain ⟨⟨t1, ht1, hP1⟩, hmin⟩ := hXw h
    have hX : ((Finset.range n).filter fun v => out.integer (n + v : ℕ) = 1) = Xw := by
      ext v
      have hval : out.integer (n + v : ℕ) = if v ∈ Xw then 1 else 0 := by
        show (if ((n + v : ℕ) : ℤ) < n then _ else _) = _
        rw [if_neg (by push_cast; omega)]
        have h' : (((n + v : ℕ) : ℤ)).toNat - n = v := by
          rw [Int.toNat_natCast]; omega
        rw [h']
      rw [Finset.mem_filter, hval]
      constructor
      · rintro ⟨-, h1⟩
        by_contra hc; rw [if_neg hc] at h1; exact absurd h1 (by norm_num)
      · intro hv
        refine ⟨?_, by rw [if_pos hv]⟩
        have := hP1.1.1 hv; rw [hV] at this; exact this
    show RootSide G r ((Finset.range n).filter fun v => out.integer (n + v : ℕ) = 1) ∧ _
    rw [hX]
    obtain ⟨t0, ht0, X0, hX0, hlt0⟩ := h
    exact ⟨hP1.1, lt_of_le_of_lt (hmin t0 ht0 X0 hX0) hlt0, ⟨t1, ht1, hP1.2⟩, hmin⟩

end BRpart3

theorem BR_main (hgroup : TerminalGroupProperty) :
    ∃ (C : ℝ) (k B : ℕ), 0 < C ∧ 0 < B ∧ BatchRecursionCorrect C k B := by
  refine ⟨12, 0, 1, by norm_num, by norm_num, ?_⟩
  intro G r b J U η hP W _ O hO
  obtain ⟨hG, hV, hr, hb, hcond, hJne, hJ, hU, hη⟩ := hP
  obtain ⟨trace, htr, hvol⟩ := BR_calls hgroup O hO r b U η hU hη J.card G J rfl hG hr hJ hb hcond
  obtain ⟨out, hout⟩ := BR_output G r J U hV hJ
  refine ⟨0, trace, out, htr, hout, ?_, ?_⟩
  · have hc1 : 1 ≤ J.card := Finset.card_pos.2 hJne
    have hcl := BR_clog_log J.card hc1
    set c : ℝ := (J.card : ℝ)
    have hc1' : (1 : ℝ) ≤ c := by simp only [c]; exact_mod_cast hc1
    have hL : 0 ≤ Real.log c := Real.log_nonneg hc1'
    have hK : 0 ≤ U / η := (div_pos hU hη).le
    have hs1 : (1 : ℝ) ≤ G.size := by
      have : 1 ≤ G.size := by
        unfold Network.size; have := Finset.card_pos.2 ⟨r, hr⟩; omega
      exact_mod_cast this
    unfold batchBudget
    set K := U / η
    set L := Real.log c
    set s : ℝ := (G.size : ℝ)
    have e1 : (5 + 2 * K) * c * (Nat.clog 2 J.card : ℝ) ≤ (5 + 2 * K) * c * (2 * (1 + L)) :=
      mul_le_mul_of_nonneg_left hcl (mul_nonneg (by linarith) (by linarith))
    have hc0 : (0 : ℝ) ≤ c := by linarith
    have e3 : 0 ≤ c * K := mul_nonneg hc0 hK
    have e2 : 0 ≤ c * K * L := mul_nonneg e3 hL
    have e4 : 0 ≤ c * L := mul_nonneg hc0 hL
    have e5 : (0 : ℝ) ≤ 5 + 2 * K := by linarith
    nlinarith
  · have hc1 : 1 ≤ J.card := Finset.card_pos.2 hJne
    have hn2 : 2 ≤ G.vertices.card := by
      obtain ⟨t, ht⟩ := hJne
      have htt := hJ ht
      rw [Finset.mem_sdiff, Finset.mem_singleton] at htt
      have hsub : ({r, t} : Finset ℕ) ⊆ G.vertices := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hr
        · exact htt.1
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm htt.2)] at hle
      omega
    have hnat : 0 + 4 + 3 * G.arcs.length + 3 * J.card + G.vertices.card ≤
        4 * G.size + 3 * J.card := by unfold Network.size; omega
    have hR : ((0 + 4 + 3 * G.arcs.length + 3 * J.card + G.vertices.card : ℕ) : ℝ) ≤
        4 * (G.size : ℝ) + 3 * (J.card : ℝ) := by exact_mod_cast hnat
    simp only [pow_zero, mul_one]
    refine hR.trans ?_
    unfold batchBudget
    set c : ℝ := (J.card : ℝ)
    have hc1' : (1 : ℝ) ≤ c := by simp only [c]; exact_mod_cast hc1
    have hL : 0 ≤ Real.log c := Real.log_nonneg hc1'
    have hK : 0 ≤ U / η := (div_pos hU hη).le
    have hs : (0 : ℝ) ≤ G.size := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ c := by linarith
    have e3 : 0 ≤ c * (U / η) := mul_nonneg hc0 hK
    have e2 : 0 ≤ c * (U / η) * Real.log c := mul_nonneg e3 hL
    have e4 : 0 ≤ c * Real.log c := mul_nonneg hc0 hL
    nlinarith

end ChenCapacityTerminals.Exact

theorem solution (hgroup : ChenCapacityTerminals.Exact.TerminalGroupProperty) :
    ∃ (C : ℝ) (k B : ℕ), 0 < C ∧ 0 < B ∧
      ChenCapacityTerminals.Exact.BatchRecursionCorrect C k B :=
  ChenCapacityTerminals.Exact.BR_main hgroup

