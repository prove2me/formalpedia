-- Prove2me | solution 1 for PrivOptTest.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:02:50.44612+00:00
-- url     : https://prove2.me/submissions/c9403c3a-0ebf-4ed8-abc4-9b8302f07083

import Mathlib
import Definitions.hex_83.hex_9c.Def_PrivOptTest_IsTester
import Definitions.hex_d9.hex_98.Def_PrivOptTest_Trie

namespace PrivOptTest

theorem opt_le_thr {n : ℕ} (SA SB : Fin n → ℝ) (θ : ℝ) :
    opt Hthr SA SB ≤ (Finset.univ.filter fun i => θ ≤ SA i).card +
      (Finset.univ.filter fun i => SB i < θ).card := by
  refine Nat.sInf_le ⟨fun x => decide (θ ≤ x), ⟨θ, fun _ => rfl⟩, ?_⟩
  simp [jointErrors]

theorem opt_eq_thr {n : ℕ} (SA SB : Fin n → ℝ) :
    ∃ θ : ℝ, opt Hthr SA SB = (Finset.univ.filter fun i => θ ≤ SA i).card +
      (Finset.univ.filter fun i => SB i < θ).card := by
  have hm := Nat.sInf_mem (s := (fun h => jointErrors h SA SB) '' Hthr)
    ⟨_, ⟨fun x => decide ((0 : ℝ) ≤ x), ⟨0, fun _ => rfl⟩, rfl⟩⟩
  obtain ⟨h, ⟨θ, hθ⟩, he⟩ := hm
  refine ⟨θ, ?_⟩
  unfold opt
  rw [← he]
  have : h = fun x => decide (θ ≤ x) := funext hθ
  subst this
  simp [jointErrors]

theorem card_filter_eq_countP {n : ℕ} (S : Fin n → ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i => P (S i)).card = (sortedRecs S).countP (fun x => decide (P x)) := by
  rw [Finset.card_def, Finset.filter_val, ← Multiset.countP_map, Fin.univ_val_map,
    Multiset.coe_countP]
  exact ((List.perm_insertionSort _ _).symm.countP_eq _)

theorem mem_blockUp {n k : ℕ} {S : Fin n → ℕ} {x : ℕ} (h : x ∈ blockUp k S) : ∃ i, S i = x := by
  unfold blockUp sortedRecs at h
  have := List.mem_of_mem_drop h
  rw [List.mem_insertionSort] at this
  simpa [List.mem_ofFn] using this

theorem mem_blockDown {n k : ℕ} {S : Fin n → ℕ} {x : ℕ} (h : x ∈ blockDown k S) :
    ∃ i, S i = x := by
  unfold blockDown sortedRecs at h
  have := List.mem_of_mem_take h
  rw [List.mem_insertionSort] at this
  simpa [List.mem_ofFn] using this

theorem count_above {n k : ℕ} (S : Fin n → ℕ) (hkn : k ≤ n) {x : ℕ} (h : x ∈ blockUp k S) :
    (Finset.univ.filter fun i => x < S i).card ≤ k - 1 := by
  unfold blockUp at h
  have hs : (sortedRecs S).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hlen : (sortedRecs S).length = n := by simp [sortedRecs]
  obtain ⟨p, q, hpq⟩ := List.append_of_mem h
  have hL : sortedRecs S = ((sortedRecs S).take (n - k) ++ p) ++ x :: q := by
    have := List.take_append_drop (n - k) (sortedRecs S)
    rw [hpq] at this
    simpa using this.symm
  have hq : q.length + 1 ≤ k := by
    have := congrArg List.length hpq
    simp [List.length_drop, hlen] at this
    omega
  rw [card_filter_eq_countP S (fun z => x < z), hL, List.countP_append, List.countP_cons]
  rw [hL, List.pairwise_append] at hs
  have h0 : ((sortedRecs S).take (n - k) ++ p).countP (fun y => decide (x < y)) = 0 := by
    rw [List.countP_eq_zero]
    intro a ha
    have := hs.2.2 a ha x (by simp)
    simp; omega
  have h1 := List.countP_le_length (p := fun y => decide (x < y)) (l := q)
  simp only [h0, lt_self_iff_false, decide_false]
  simp
  omega

theorem count_below {n k : ℕ} (S : Fin n → ℕ) {y : ℕ} (h : y ∈ blockDown k S) :
    (Finset.univ.filter fun i => S i < y).card ≤ k - 1 := by
  unfold blockDown at h
  have hs : (sortedRecs S).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  obtain ⟨p, q, hpq⟩ := List.append_of_mem h
  have hL : sortedRecs S = p ++ y :: (q ++ (sortedRecs S).drop k) := by
    have := List.take_append_drop k (sortedRecs S)
    rw [hpq] at this
    simpa using this.symm
  have hp : p.length + 1 ≤ k := by
    have h1 := congrArg List.length hpq
    have h2 := List.length_take_le k (sortedRecs S)
    simp at h1
    omega
  rw [card_filter_eq_countP S (fun z => z < y), hL, List.countP_append, List.countP_cons]
  rw [hL, List.pairwise_append] at hs
  have h0 : (q ++ (sortedRecs S).drop k).countP (fun z => decide (z < y)) = 0 := by
    rw [List.countP_eq_zero]
    intro a ha
    have := List.rel_of_pairwise_cons hs.2.1 ha
    simp; omega
  have h1 := List.countP_le_length (p := fun z => decide (z < y)) (l := p)
  simp only [h0, lt_self_iff_false, decide_false]
  simp
  omega

end PrivOptTest

open PrivOptTest in
theorem solution {n : ℕ} (SA SB : Fin n → ℕ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    PrivOptTest.opt PrivOptTest.Hthr (fun i => ((PrivOptTest.psiA (SA i) : ℕ) : ℝ))
        (fun i => ((PrivOptTest.psiB (SB i) : ℕ) : ℝ)) =
        PrivOptTest.opt PrivOptTest.Hthr (fun i => ((SA i : ℕ) : ℝ)) (fun i => ((SB i : ℕ) : ℝ)) ∧
      (PrivOptTest.opt PrivOptTest.Hthr (fun i => ((SA i : ℕ) : ℝ)) (fun i => ((SB i : ℕ) : ℝ)) = 0 →
        PrivOptTest.MatchOrder (PrivOptTest.blockUp k fun i => PrivOptTest.psiA (SA i))
          (PrivOptTest.blockDown k fun i => PrivOptTest.psiB (SB i))) ∧
      (2 * k - 1 ≤ PrivOptTest.opt PrivOptTest.Hthr (fun i => ((SA i : ℕ) : ℝ))
          (fun i => ((SB i : ℕ) : ℝ)) →
        PrivOptTest.FarOrder (PrivOptTest.blockUp k fun i => PrivOptTest.psiA (SA i))
          (PrivOptTest.blockDown k fun i => PrivOptTest.psiB (SB i))) := by
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · obtain ⟨θ, hθ⟩ := opt_eq_thr (fun i => ((SA i : ℕ) : ℝ)) (fun i => ((SB i : ℕ) : ℝ))
      rw [hθ]
      refine (opt_le_thr _ _ (2 * (⌈θ⌉ : ℝ))).trans (le_of_eq ?_)
      congr 1
      · refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
        simp only [psiA]
        have h1 : θ ≤ ((SA i : ℤ) : ℝ) ↔ ⌈θ⌉ ≤ (SA i : ℤ) := Int.ceil_le.symm
        have h2 : 2 * (⌈θ⌉ : ℝ) ≤ (((2 * SA i + 1 : ℕ) : ℤ) : ℝ) ↔
            2 * ⌈θ⌉ ≤ ((2 * SA i + 1 : ℕ) : ℤ) := by
          exact_mod_cast Iff.rfl
        push_cast at h1 h2 ⊢
        rw [h1, h2]; omega
      · refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
        simp only [psiB]
        have h1 : ((SB i : ℤ) : ℝ) < θ ↔ (SB i : ℤ) < ⌈θ⌉ := Int.lt_ceil.symm
        have h2 : (((2 * SB i : ℕ) : ℤ) : ℝ) < 2 * (⌈θ⌉ : ℝ) ↔
            ((2 * SB i : ℕ) : ℤ) < 2 * ⌈θ⌉ := by
          exact_mod_cast Iff.rfl
        push_cast at h1 h2 ⊢
        rw [h1, h2]; omega
    · obtain ⟨θ, hθ⟩ := opt_eq_thr (fun i => ((psiA (SA i) : ℕ) : ℝ))
        (fun i => ((psiB (SB i) : ℕ) : ℝ))
      rw [hθ]
      refine (opt_le_thr _ _ ((θ - 1) / 2)).trans (add_le_add (le_of_eq ?_) ?_)
      · refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
        simp only [psiA]
        push_cast
        constructor <;> intro h <;> linarith
      · apply Finset.card_le_card
        intro i hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have := hx.2
        simp only [psiB] at this ⊢
        push_cast
        linarith
  · intro h0 a ha b hb
    obtain ⟨θ, hθ⟩ := opt_eq_thr (fun i => ((SA i : ℕ) : ℝ)) (fun i => ((SB i : ℕ) : ℝ))
    rw [h0] at hθ
    obtain ⟨i, rfl⟩ := mem_blockUp ha
    obtain ⟨j, rfl⟩ := mem_blockDown hb
    have hA : (Finset.univ.filter fun i => θ ≤ ((SA i : ℕ) : ℝ)) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have hB : (Finset.univ.filter fun i => ((SB i : ℕ) : ℝ) < θ) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    rw [Finset.filter_eq_empty_iff] at hA hB
    have h1 := not_le.mp (hA (Finset.mem_univ i))
    have h2 := not_lt.mp (hB (Finset.mem_univ j))
    have h3 : (SA i : ℝ) < SB j := by linarith
    have h4 : SA i < SB j := by exact_mod_cast h3
    simp only [psiA, psiB]; omega
  · intro hopt a ha b hb
    by_contra hc
    push Not at hc
    obtain ⟨i, rfl⟩ := mem_blockUp ha
    obtain ⟨j, rfl⟩ := mem_blockDown hb
    have hu := count_above (fun i => psiA (SA i)) hkn ha
    have hd := count_below (fun i => psiB (SB i)) hb
    have hle := opt_le_thr (fun i => ((SA i : ℕ) : ℝ)) (fun i => ((SB i : ℕ) : ℝ)) (SB j : ℝ)
    have c1 : (Finset.univ.filter fun i' => ((SB j : ℕ) : ℝ) ≤ ((SA i' : ℕ) : ℝ)).card ≤
        (Finset.univ.filter fun i' => psiA (SA i) < psiA (SA i')).card := by
      apply Finset.card_le_card
      intro i' hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have := hx.2
      simp only [Nat.cast_le] at this
      simp only [psiA, psiB] at hc ⊢
      omega
    have c2 : (Finset.univ.filter fun i' => ((SB i' : ℕ) : ℝ) < ((SB j : ℕ) : ℝ)).card ≤
        (Finset.univ.filter fun i' => psiB (SB i') < psiB (SB j)).card := by
      apply Finset.card_le_card
      intro i' hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have := hx.2
      simp only [Nat.cast_lt] at this
      simp only [psiB]
      omega
    omega
