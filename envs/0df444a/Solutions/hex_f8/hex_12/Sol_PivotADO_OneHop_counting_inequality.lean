-- Prove2me | solution 1 for PivotADO.OneHop.counting_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:16:55.63479+00:00
-- url     : https://prove2.me/submissions/563d6863-6016-4de6-bd5a-fcaf0b71281f

import Definitions.hex_58.hex_a7.Def_PivotADO_OneHop_Charging
import Theorems.hex_4b.hex_d5.Thm_PivotADO_OneHop_claim_1_1
import Theorems.hex_01.hex_5a.Thm_PivotADO_OneHop_claim_1_2
import Theorems.hex_bc.hex_59.Thm_PivotADO_OneHop_claim_1_3

set_option autoImplicit false
open scoped Classical

namespace PivotADO.OneHop.SolCNT
open PivotADO.OneHop

theorem exists_realizes {V : Type*} {G : SimpleGraph V} {r : ℕ} {k : ℝ}
    (O : Oracle G r k) (u v : V) : ∃ pu pv, Realizes O u v pu pv := by
  have hne : (O.pivots u ×ˢ O.pivots v).Nonempty :=
    ⟨(u, v), Finset.mem_product.mpr ⟨O.self_mem u, O.self_mem v⟩⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (O.pivots u ×ˢ O.pivots v)
    (fun p => walkWeight O.storage u v p.1 p.2) hne
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
  refine ⟨p.1, p.2, h1, h2, le_antisymm ?_ ?_⟩
  · unfold estimate
    refine le_iInf₂ (fun a ha => le_iInf₂ (fun b hb => ?_))
    exact hmin (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)
  · unfold estimate
    exact (iInf₂_le p.1 h1).trans (iInf₂_le p.2 h2)

end PivotADO.OneHop.SolCNT

open PivotADO.OneHop

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) (d g r : ℕ) (k : ℝ)
    (hd : G.IsRegularOfDegree d) (hg : G.egirth = (g : ℕ∞)) (hd3 : 3 ≤ d)
    (hr : 1 ≤ r) (hk : 1 ≤ k) (O : Oracle G r k) (P : PathSystem G)
    (hlarge : 2 * alignmentDepth d r + 1 ≤ pairDistance g k) :
    let c := pairDistance g k
    let t := alignmentDepth d r
    (1 / 4 : ℝ) * (Fintype.card V : ℝ) * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ (c - 1) ≤
      2 * (k * (c : ℝ) + 1) * ((d - 1 : ℕ) : ℝ) ^ (2 * t) * (edgeCount O.storage.graph : ℝ) := by
  intro c t
  have h11 := claim_1_1 G d g r k hd hg hd3 hr hk O P hlarge
  have h13 := fun e he => claim_1_3 G d g r k hd hg hd3 hr hk O P hlarge e he
  simp only at h11 h13
  set B : ℝ := 2 * (k * (c : ℝ) + 1) * ((d - 1 : ℕ) : ℝ) ^ (2 * t) with hB
  -- covering
  have hsub : (nonAlignedPairs O P c t).toFinset ⊆
      O.storage.graph.edgeFinset.biUnion (fun e => (chargedPairs O P c t e).toFinset) := by
    intro q hq
    rw [Set.mem_toFinset] at hq
    obtain ⟨u, v, rfl, hna⟩ := hq
    obtain ⟨pu, pv, hre⟩ := PivotADO.OneHop.SolCNT.exists_realizes O u v
    obtain ⟨_, _, hadj, _⟩ := claim_1_2 G d g r k hd hg hd3 hr hk O P hlarge u v pu pv hna hre
    rw [Finset.mem_biUnion]
    refine ⟨s(pu, pv), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset]; exact hadj
    · rw [Set.mem_toFinset]; exact ⟨u, v, pu, pv, rfl, hna, hre, rfl⟩
  have hcardNA : (Nat.card (nonAlignedPairs O P c t) : ℝ) ≤ (edgeCount O.storage.graph : ℝ) * B := by
    rw [Nat.card_eq_card_toFinset]
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ((∑ e ∈ O.storage.graph.edgeFinset, (chargedPairs O P c t e).toFinset.card : ℕ) : ℝ)
        ≤ ∑ e ∈ O.storage.graph.edgeFinset, B := by
      push_cast
      refine Finset.sum_le_sum (fun e he => ?_)
      rw [← Nat.card_eq_card_toFinset]
      exact h13 e (SimpleGraph.mem_edgeFinset.mp he)
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (O.storage.graph.edgeFinset.card : ℝ) = (edgeCount O.storage.graph : ℝ) := by
      unfold edgeCount
      rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
    rw [h3] at h2
    exact le_trans (by exact_mod_cast h1) h2
  have h11r : ((Fintype.card V * d * (d - 1) ^ (c - 1) : ℕ) : ℝ)
      ≤ 4 * (Nat.card (nonAlignedPairs O P c t) : ℝ) := by exact_mod_cast h11
  push_cast at h11r
  have hdcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hdcast] at h11r ⊢
  nlinarith [h11r, hcardNA]
