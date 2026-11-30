-- Prove2me | solution 1 for HypRecov.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:43:29.554292+00:00
-- url     : https://prove2.me/submissions/40861042-c3b2-4c8e-a20c-df9c82863cc7

import Mathlib
import Definitions.hex_fb.hex_c4.Def_HypRecov_crisp
import Definitions.hex_dc.hex_77.Def_HypRecov_cutW
import Definitions.hex_4d.hex_41.Def_HypRecov_twoSection

open HypRecov

namespace HypRecov.FC71

theorem cutW_append {n : ℕ} (L₁ L₂ : List (Finset (Fin n) × ℕ)) (S : Finset (Fin n)) :
    cutW (L₁ ++ L₂) S = cutW L₁ S + cutW L₂ S := by
  simp [cutW, List.filter_append]

theorem cutW_const {n : ℕ} (A : Finset (Finset (Fin n))) (w : ℕ) (S : Finset (Fin n)) :
    cutW (A.toList.map (fun t => (t, w))) S = w * (bdry A S).card := by
  unfold cutW bdry
  rw [List.filter_map, List.map_map]
  have : (Prod.snd ∘ fun t : Finset (Fin n) => (t, w)) = fun _ => w := rfl
  rw [this, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  congr 1
  rw [Finset.card_def, Finset.filter_val, ← Finset.coe_toList A,
    Multiset.filter_coe, Multiset.coe_card]
  rfl

/-- If reachability in the two-section of `A` implies reachability in that of `B`, then any cut
crossed by an edge of `A` is crossed by an edge of `B`. -/
theorem bdry_nonempty_of_reach {n : ℕ} (A B : Finset (Finset (Fin n)))
    (h : ∀ u v : Fin n, (twoSection A).Reachable u v → (twoSection B).Reachable u v)
    (S : Finset (Fin n)) (hA : (bdry A S).Nonempty) : (bdry B S).Nonempty := by
  obtain ⟨t, ht⟩ := hA
  obtain ⟨htA, ⟨a, ha⟩, ⟨b, hb⟩⟩ := Finset.mem_filter.1 ht
  rw [Finset.mem_inter] at ha
  rw [Finset.mem_sdiff] at hb
  have hadj : (twoSection A).Adj a b := ⟨by rintro rfl; exact hb.2 ha.2, t, htA, ha.1, hb.1⟩
  obtain ⟨p⟩ := h a b hadj.reachable
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (S : Set (Fin n)) ha.2 hb.2
  obtain ⟨-, e, he, hx, hy⟩ := d.adj
  exact ⟨e, Finset.mem_filter.2 ⟨he, ⟨d.fst, Finset.mem_inter.2 ⟨hx, hd1⟩⟩,
    ⟨d.snd, Finset.mem_sdiff.2 ⟨hy, hd2⟩⟩⟩⟩

theorem cut_split {n : ℕ} (E F : Finset (Finset (Fin n))) (hF : F ⊆ E) (S : Finset (Fin n)) :
    cut E S = (bdry F S).card + (bdry (E \ F) S).card := by
  unfold cut bdry
  conv_lhs => rw [← Finset.union_sdiff_of_subset hF]
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter Finset.disjoint_sdiff

/-- Under `crisp E k ⊆ F`, if an edge of `E \ F` crosses `S` then `cut E S ≥ k`. -/
theorem le_cut_of_uncrisp {n : ℕ} (E F : Finset (Finset (Fin n))) (k : ℕ)
    (hF1 : crisp E k ⊆ F) (S : Finset (Fin n)) (h : (bdry (E \ F) S).Nonempty) : k ≤ cut E S := by
  by_contra hlt
  push Not at hlt
  obtain ⟨e, he⟩ := h
  obtain ⟨heEF, hcr⟩ := Finset.mem_filter.1 he
  have hmem : e ∈ crisp E k := by
    unfold crisp
    rw [Finset.mem_biUnion]
    exact ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩,
      Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 heEF).1, hcr⟩⟩
  exact (Finset.mem_sdiff.1 heEF).2 (hF1 hmem)

end HypRecov.FC71

open HypRecov.FC71 in
theorem solution {n : ℕ} (E F Tr : Finset (Finset (Fin n))) (k : ℕ) (hF1 : crisp E k ⊆ F)
    (hF2 : F ⊆ E) (hTr2 : ∀ t ∈ Tr, t.card = 2)
    (hTr : ∀ u v : Fin n, (twoSection Tr).Reachable u v ↔ (twoSection (E \ F)).Reachable u v)
    (S : Finset (Fin n)) :
    min (cut E S) k =
      min (cutW (Tr.toList.map (fun t => (t, k)) ++ F.toList.map (fun e => (e, 1))) S) k := by
  rw [cutW_append, cutW_const, cutW_const, one_mul, cut_split E F hF2]
  rcases (bdry Tr S).eq_empty_or_nonempty with hT | hT
  · have hEF : bdry (E \ F) S = ∅ := by
      rcases (bdry (E \ F) S).eq_empty_or_nonempty with h | h
      · exact h
      · obtain ⟨x, hx⟩ := bdry_nonempty_of_reach (E \ F) Tr (fun u v => (hTr u v).2) S h
        rw [hT] at hx
        simp at hx
    rw [hT, hEF]
    simp
  · have hk : k ≤ cut E S :=
      le_cut_of_uncrisp E F k hF1 S (bdry_nonempty_of_reach Tr (E \ F) (fun u v => (hTr u v).1) S hT)
    rw [cut_split E F hF2] at hk
    have h1 : 1 ≤ (bdry Tr S).card := Finset.card_pos.2 hT
    have h2 : k ≤ k * (bdry Tr S).card := Nat.le_mul_of_pos_right k h1
    omega
