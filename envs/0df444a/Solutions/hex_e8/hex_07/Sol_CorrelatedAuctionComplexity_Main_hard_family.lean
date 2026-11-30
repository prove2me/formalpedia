-- Prove2me | solution 1 for CorrelatedAuctionComplexity.Main.hard_family
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:07:31.050057+00:00
-- url     : https://prove2.me/submissions/7b5238d3-d597-49a8-9eb3-9762ae9c4348

import Definitions.hex_92.hex_9c.Def_CorrelatedAuctionComplexity_Main_GeneralizedCircuit
import Definitions.hex_95.hex_73.Def_CorrelatedAuctionComplexity_Main_AuctionTransforms

set_option autoImplicit false

namespace CorrelatedAuctionComplexity.Main
namespace GA

theorem sum_fin_list {α : Type} (l : List α) (f : α → ℝ) (m : ℕ) (hm : m = l.length) :
    ∑ j : Fin m, (if h : j.val < l.length then f l[j.val] else 0) = (l.map f).sum := by
  subst hm
  rw [← Fin.sum_univ_fun_getElem]
  exact Finset.sum_congr rfl (fun j _ => by simp [j.isLt])

theorem occurs_split {N : Type} [Fintype N] [DecidableEq N] (H : HDFPA N) (G : Gadget N)
    (scale : ℝ) (P B Q : List (AuctionEdge N)) (hL : H.edges = P ++ B ++ Q)
    (hlen : B.length = G.auctions.length)
    (hB : ∀ j (hj : j < B.length), B[j].participants = (G.auctions[j]'(hlen ▸ hj)).participants ∧
      ((B[j].weight : ℚ) : ℝ) = ((G.auctions[j]'(hlen ▸ hj)).weight : ℝ) * scale)
    (haux : ∀ E ∈ P ++ Q, ∀ a ∈ G.auxiliaries, a ∉ E.participants) :
    ∃ ids, Occurs H G ids scale ∧
      (∀ f : AuctionEdge N → ℝ, ∑ e ∈ gadgetEdges H G ids, f (H.edge e) = (B.map f).sum) ∧
      (∀ f : AuctionEdge N → ℝ, ∑ e ∈ Finset.univ \ gadgetEdges H G ids, f (H.edge e) =
        (P.map f).sum + (Q.map f).sum) := by
  obtain ⟨bids, value, edges⟩ := H
  simp only at hL
  subst hL
  let ids : Fin G.auctions.length → Fin (P ++ B ++ Q).length :=
    fun j => ⟨P.length + j.val, by simp; omega⟩
  have hinj : Function.Injective ids := by
    intro a b h
    simp only [ids, Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  have hget : ∀ j : Fin G.auctions.length, (P ++ B ++ Q)[(ids j).val] = B[j.val]'(by omega) := by
    intro j
    simp only [ids]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    congr 1; omega
  have hgad : ∀ f : AuctionEdge N → ℝ, ∑ e ∈ gadgetEdges ⟨bids, value, P ++ B ++ Q⟩ G ids,
      f (HDFPA.edge ⟨bids, value, P ++ B ++ Q⟩ e) = (B.map f).sum := by
    intro f
    unfold gadgetEdges
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    rw [← sum_fin_list B f G.auctions.length hlen.symm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [HDFPA.edge]
    rw [dif_pos (by omega)]
    exact congrArg f (hget j)
  refine ⟨ids, ⟨hinj, fun j => ?_, ?_⟩, hgad, fun f => ?_⟩
  · simp only [HDFPA.edge, Fin.getElem_fin]
    rw [hget j]
    exact hB j.val (by omega)
  · intro e he a ha hmem
    simp only [Set.mem_range, not_exists] at he
    have hcase : e.val < P.length ∨ P.length + B.length ≤ e.val := by
      by_contra hc
      push Not at hc
      exact he ⟨e.val - P.length, by omega⟩ (Fin.ext (by simp [ids]; omega))
    simp only [HDFPA.edge, Fin.getElem_fin] at hmem
    rcases hcase with hc | hc
    · have : (P ++ B ++ Q)[e.val] = P[e.val] := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hc]
      rw [this] at hmem
      exact haux _ (List.mem_append_left _ (List.getElem_mem _)) a ha hmem
    · have : (P ++ B ++ Q)[e.val] = Q[e.val - (P.length + B.length)]'(by
          have := e.isLt; simp at this; omega) := by
        rw [List.getElem_append_right (by simp; omega)]
        congr 1; simp
      rw [this] at hmem
      exact haux _ (List.mem_append_right _ (List.getElem_mem _)) a ha hmem
  · have htot : ∑ e, f (HDFPA.edge ⟨bids, value, P ++ B ++ Q⟩ e) =
        ((P ++ B ++ Q).map f).sum := by
      simp only [HDFPA.edge]
      exact Fin.sum_univ_fun_getElem _ f
    have := Finset.sum_sdiff (s₁ := gadgetEdges ⟨bids, value, P ++ B ++ Q⟩ G ids)
      (s₂ := Finset.univ) (f := fun e => f (HDFPA.edge ⟨bids, value, P ++ B ++ Q⟩ e))
      (Finset.subset_univ _)
    rw [htot, hgad] at this
    simp only [List.map_append, List.sum_append] at this
    linarith

theorem flatMap_split {α : Type} {n : ℕ} (F : Fin n → List α) (i : Fin n) :
    (List.finRange n).flatMap F = ((List.finRange n).take i).flatMap F ++ F i ++
      ((List.finRange n).drop (i.val+1)).flatMap F := by
  conv_lhs => rw [← List.take_append_drop i.val (List.finRange n)]
  rw [List.drop_eq_getElem_cons (by simp)]
  simp [List.flatMap_append, List.getElem_finRange]

theorem mem_take_ne {n : ℕ} (i x : Fin n) (hx : x ∈ (List.finRange n).take i.val) : x ≠ i := by
  rintro rfl
  obtain ⟨k, hk, hkx⟩ := List.mem_take_iff_getElem.1 hx
  rw [List.getElem_finRange] at hkx
  have := congrArg Fin.val hkx
  simp at this hk
  omega

theorem mem_drop_ne {n : ℕ} (i x : Fin n) (hx : x ∈ (List.finRange n).drop (i.val+1)) : x ≠ i := by
  rintro rfl
  obtain ⟨k, hk, hkx⟩ := List.mem_drop_iff_getElem.1 hx
  rw [List.getElem_finRange] at hkx
  have := congrArg Fin.val hkx
  simp at this
  omega

end GA
end CorrelatedAuctionComplexity.Main

namespace CorrelatedAuctionComplexity.Main
namespace GA
open GeneralizedCircuit

variable (C : GeneralizedCircuit)

theorem gateAuctions_sum (g : Fin C.gates.length) (u v w : Fin C.n)
    (hg : C.gates[g] = .sum u v w) :
    ∃ (h0 : 0 < (C.gates[g]).auxCount) (hz : ∀ j : Fin 6, j.val + 1 < (C.gates[g]).auxCount),
      C.gateAuctions g = (sumGadget (C.inputBidder u) (C.inputBidder v) (C.outputBidder w)
        (.inr (.inr ⟨g, ⟨0, h0⟩⟩)) (fun j => .inr (.inr ⟨g, ⟨j.val + 1, hz j⟩⟩))).auctions := by
  refine ⟨by rw [hg]; simp [Gate.auxCount], fun j => by rw [hg]; simp [Gate.auxCount]; omega, ?_⟩
  unfold gateAuctions
  split
  · rename_i u' v' w' heq
    rw [hg] at heq
    cases heq
    rfl
  · rename_i u' w' heq
    rw [hg] at heq
    cases heq

theorem gateAuctions_neg (g : Fin C.gates.length) (u w : Fin C.n)
    (hg : C.gates[g] = .neg u w) :
    ∃ (h0 : 0 < (C.gates[g]).auxCount) (hz : ∀ j : Fin 2, j.val + 1 < (C.gates[g]).auxCount),
      C.gateAuctions g = (notGadget (C.inputBidder u) (C.outputBidder w)
        (.inr (.inr ⟨g, ⟨0, h0⟩⟩)) (fun j => .inr (.inr ⟨g, ⟨j.val + 1, hz j⟩⟩))).auctions := by
  refine ⟨by rw [hg]; simp [Gate.auxCount], fun j => by rw [hg]; simp [Gate.auxCount]; omega, ?_⟩
  unfold gateAuctions
  split
  · rename_i u' v' w' heq
    rw [hg] at heq
    cases heq
  · rename_i u' w' heq
    rw [hg] at heq
    cases heq
    rfl

/-- The COPY block of node `u`. -/
def cb (u : Fin C.n) : List (AuctionEdge C.HardBidder) :=
  (copyGadget (C.outputBidder u) (C.inputBidder u) (C.copyHelper u) (C.copyAnchor u)).auctions.map
    fun e => ⟨e.participants, 40 * e.weight⟩

theorem edges_eq : C.hardHDFPA.edges =
    (List.finRange C.n).flatMap (cb C) ++ (List.finRange C.gates.length).flatMap C.gateAuctions := rfl

theorem copy_part (u : Fin C.n) (E : AuctionEdge C.HardBidder) (hE : E ∈ cb C u)
    (b : C.HardBidder) (hb : b ∈ E.participants) :
    b = C.outputBidder u ∨ b = C.inputBidder u ∨ ∃ j, b = .inr (.inl (u, j)) := by
  simp only [cb, copyGadget, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    simp [copyHelper, copyAnchor]

theorem gate_part (g : Fin C.gates.length) (E : AuctionEdge C.HardBidder)
    (hE : E ∈ C.gateAuctions g) (b : C.HardBidder) (hb : b ∈ E.participants) :
    (∃ u ∈ (C.gates[g]).inputs, b = C.inputBidder u) ∨ b = C.outputBidder (C.gates[g]).output ∨
      ∃ j, b = .inr (.inr ⟨g, j⟩) := by
  have key : ∀ G : Gate C.n, C.gates[g] = G →
      (∃ u ∈ G.inputs, b = C.inputBidder u) ∨ b = C.outputBidder G.output ∨
        ∃ j, b = .inr (.inr ⟨g, j⟩) := by
    intro G hG
    rcases G with ⟨u, v, w⟩ | ⟨u, w⟩
    · obtain ⟨h0, hz, he⟩ := gateAuctions_sum C g u v w hG
      rw [he] at hE
      simp only [sumGadget, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb <;>
        rcases hb with rfl | rfl | rfl | rfl <;>
        simp [Gate.inputs, Gate.output]
    · obtain ⟨h0, hz, he⟩ := gateAuctions_neg C g u w hG
      rw [he] at hE
      simp only [notGadget, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl | rfl | rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb <;>
        rcases hb with rfl | rfl | rfl | rfl <;>
        simp [Gate.inputs, Gate.output]
  exact key _ rfl

theorem mem_edges (E : AuctionEdge C.HardBidder) (hE : E ∈ C.hardHDFPA.edges) :
    (∃ u, E ∈ cb C u) ∨ ∃ g, E ∈ C.gateAuctions g := by
  rw [edges_eq] at hE
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hE
  exact hE

end GA
end CorrelatedAuctionComplexity.Main

namespace CorrelatedAuctionComplexity.Main
namespace GA
open GeneralizedCircuit

variable (C : GeneralizedCircuit)

theorem edge_prop (E : AuctionEdge C.HardBidder) (hE : E ∈ C.hardHDFPA.edges) :
    E.participants.Nonempty ∧ 0 < E.weight ∧ E.participants.card ≤ 4 := by
  rcases mem_edges C E hE with ⟨u, hu⟩ | ⟨g, hg⟩
  · simp only [cb, copyGadget, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by simp, by norm_num, ?_⟩ <;>
      first
      | exact (Finset.card_le_four).trans (by norm_num)
      | exact (Finset.card_le_three).trans (by norm_num)
      | exact (Finset.card_le_two).trans (by norm_num)
      | simp
  · rcases hG : C.gates[g] with ⟨u, v, w⟩ | ⟨u, w⟩
    · obtain ⟨h0, hz, he⟩ := gateAuctions_sum C g u v w hG
      rw [he] at hg
      simp only [sumGadget, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨by simp, by norm_num, ?_⟩ <;>
        first
        | exact (Finset.card_le_four).trans (by norm_num)
        | exact (Finset.card_le_three).trans (by norm_num)
        | exact (Finset.card_le_two).trans (by norm_num)
        | simp
    · obtain ⟨h0, hz, he⟩ := gateAuctions_neg C g u w hG
      rw [he] at hg
      simp only [notGadget, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨by simp, by norm_num, ?_⟩ <;>
        first
        | exact (Finset.card_le_four).trans (by norm_num)
        | exact (Finset.card_le_three).trans (by norm_num)
        | exact (Finset.card_le_two).trans (by norm_num)
        | simp

theorem cb_sub (u : Fin C.n) : ∀ E ∈ cb C u, E ∈ C.hardHDFPA.edges := by
  intro E hE
  rw [edges_eq]
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨u, List.mem_finRange u, hE⟩)

theorem gate_sub (g : Fin C.gates.length) : ∀ E ∈ C.gateAuctions g, E ∈ C.hardHDFPA.edges := by
  intro E hE
  rw [edges_eq]
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨g, List.mem_finRange g, hE⟩)

theorem covered (i : C.HardBidder) : ∃ E ∈ C.hardHDFPA.edges, i ∈ E.participants := by
  rcases i with ⟨u, b⟩ | ⟨u, j⟩ | ⟨g, j⟩
  · cases b
    · exact ⟨_, cb_sub C u ⟨{C.inputBidder u}, 40 * 9⟩ (by simp [cb, copyGadget]),
        by simp [inputBidder]⟩
    · exact ⟨_, cb_sub C u ⟨{C.outputBidder u}, 40 * 24⟩ (by simp [cb, copyGadget]),
        by simp [outputBidder]⟩
  · rcases j with ⟨j, hj⟩
    rcases j with _ | _ | _ | _ | j
    · exact ⟨_, cb_sub C u ⟨{C.copyHelper u}, 40 * 36⟩ (by simp [cb, copyGadget]),
        by simp [copyHelper]⟩
    · exact ⟨_, cb_sub C u ⟨{C.outputBidder u, C.copyHelper u, C.copyAnchor u 0}, 40 * 12⟩
        (by simp [cb, copyGadget]), by simp [copyAnchor]⟩
    · exact ⟨_, cb_sub C u ⟨{C.inputBidder u, C.copyHelper u, C.copyAnchor u 1,
        C.copyAnchor u 2}, 40 * 16⟩ (by simp [cb, copyGadget]), by simp [copyAnchor]⟩
    · exact ⟨_, cb_sub C u ⟨{C.inputBidder u, C.copyHelper u, C.copyAnchor u 1,
        C.copyAnchor u 2}, 40 * 16⟩ (by simp [cb, copyGadget]), by simp [copyAnchor]⟩
    · omega
  · rcases j with ⟨j, hj⟩
    have key : ∀ G : Gate C.n, C.gates[g] = G →
        ∃ E ∈ C.hardHDFPA.edges, (Sum.inr (Sum.inr ⟨g, ⟨j, hj⟩⟩) : C.HardBidder) ∈ E.participants := by
      intro G hG
      rcases G with ⟨u, v, w⟩ | ⟨u, w⟩
      · obtain ⟨h0, hz, he⟩ := gateAuctions_sum C g u v w hG
        have hj' : j < 7 := by simp only [hG, Gate.auxCount] at hj; omega
        have cov : ∀ k (hk : k < 6), (Sum.inr (Sum.inr ⟨g, ⟨j, hj⟩⟩) : C.HardBidder) ∈
            ((sumGadget (C.inputBidder u) (C.inputBidder v) (C.outputBidder w)
              (.inr (.inr ⟨g, ⟨0, h0⟩⟩)) (fun j => .inr (.inr ⟨g, ⟨j.val + 1, hz j⟩⟩))).auctions[k]'
              (by simp [sumGadget]; omega)).participants →
            ∃ E ∈ C.hardHDFPA.edges, (Sum.inr (Sum.inr ⟨g, ⟨j, hj⟩⟩) : C.HardBidder) ∈ E.participants :=
          fun k hk hm => ⟨_, gate_sub C g _ (by rw [he]; exact List.getElem_mem _), hm⟩
        interval_cases j
        · exact cov 4 (by omega) (by simp [sumGadget])
        · exact cov 0 (by omega) (by simp [sumGadget])
        · exact cov 0 (by omega) (by simp [sumGadget])
        · exact cov 1 (by omega) (by simp [sumGadget])
        · exact cov 1 (by omega) (by simp [sumGadget])
        · exact cov 3 (by omega) (by simp [sumGadget])
        · exact cov 3 (by omega) (by simp [sumGadget])
      · obtain ⟨h0, hz, he⟩ := gateAuctions_neg C g u w hG
        have hj' : j < 3 := by simp only [hG, Gate.auxCount] at hj; omega
        have cov : ∀ k (hk : k < 5), (Sum.inr (Sum.inr ⟨g, ⟨j, hj⟩⟩) : C.HardBidder) ∈
            ((notGadget (C.inputBidder u) (C.outputBidder w)
              (.inr (.inr ⟨g, ⟨0, h0⟩⟩)) (fun j => .inr (.inr ⟨g, ⟨j.val + 1, hz j⟩⟩))).auctions[k]'
              (by simp [notGadget]; omega)).participants →
            ∃ E ∈ C.hardHDFPA.edges, (Sum.inr (Sum.inr ⟨g, ⟨j, hj⟩⟩) : C.HardBidder) ∈ E.participants :=
          fun k hk hm => ⟨_, gate_sub C g _ (by rw [he]; exact List.getElem_mem _), hm⟩
        interval_cases j
        · exact cov 3 (by omega) (by simp [notGadget])
        · exact cov 2 (by omega) (by simp [notGadget])
        · exact cov 2 (by omega) (by simp [notGadget])
    exact key _ rfl

theorem hard_family_GA (hn : 0 < C.n) : HardFamily C.hardHDFPA := by
  refine ⟨⟨⟨.inl (⟨0, hn⟩, true)⟩, by simp [hardHDFPA], ?_, ?_, ?_, covered C⟩, rfl, ?_, ?_⟩
  · intro b hb
    simp only [hardHDFPA, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> norm_num
  · intro i
    rcases i with ⟨u, b⟩ | ⟨u, j⟩ | ⟨g, j⟩ <;> simp only [hardHDFPA] <;> split_ifs <;> norm_num
  · intro E hE
    exact ⟨(edge_prop C E hE).1, (edge_prop C E hE).2.1⟩
  · intro i
    rcases i with ⟨u, b⟩ | ⟨u, j⟩ | ⟨g, j⟩ <;> simp only [hardHDFPA] <;> split_ifs <;> simp
  · intro E hE
    exact (edge_prop C E hE).2.2

end GA
end CorrelatedAuctionComplexity.Main

open CorrelatedAuctionComplexity.Main

theorem solution (C : GeneralizedCircuit) (hC : C.WellFormed) (hn : 0 < C.n) :
    HardFamily C.hardHDFPA :=
  GA.hard_family_GA C hn
