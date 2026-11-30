-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.reverse_flow_cut_answer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:44:11.598484+00:00
-- url     : https://prove2.me/submissions/41f811d3-0667-4316-9491-8c2c775e1551

import Theorems.hex_dc.hex_e7.Thm_ChenCapacityTerminals_Exact_reverse_cut_complement

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (s t : ℕ) (flow : ℕ → ℝ) (X : Finset ℕ)
    (h : FlowCutAnswer G s t flow X) :
    -- the same arc flow, read on the reversed arcs, answers the reversed query (t, s)
    -- with the complementary shore V \ X
    FlowCutAnswer (reverseNetwork G) t s flow (G.vertices \ X) ∧
    ∀ v, divergence (reverseNetwork G) flow v = - divergence G flow v := by
  obtain ⟨hV, hs, ht, hst, ⟨⟨hXV, -, hsX⟩, htX⟩, hb, hc, hval⟩ := h
  have hlen : (reverseNetwork G).arcs.length = G.arcs.length := by
    simp [reverseNetwork]
  have hdiv : ∀ v, divergence (reverseNetwork G) flow v = - divergence G flow v := by
    intro v
    unfold divergence
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (finCongr hlen) _ _ ?_
    intro i
    simp only [Network.incidence, finCongr_apply, Fin.coe_cast, List.get_eq_getElem]
    simp only [reverseNetwork, List.getElem_map]
    ring
  have hrV : (reverseNetwork G).Valid := by
    intro e he
    simp only [reverseNetwork, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact ⟨(hV e' he').2.1, (hV e' he').1, (hV e' he').2.2⟩
  -- total divergence vanishes, so div t = - div s
  have htot : (G.vertices.sum fun v => divergence G flow v) = 0 := by
    unfold divergence
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    have h1 : G.incidence.tail i ∈ G.vertices := (hV _ (List.get_mem _ _)).1
    have h2 : G.incidence.head i ∈ G.vertices := (hV _ (List.get_mem _ _)).2.1
    rw [sum_sub_distrib, sum_ite_eq, sum_ite_eq, if_pos h1, if_pos h2]
    simp
  have hts : divergence G flow t = - divergence G flow s := by
    have h1 := add_sum_erase G.vertices (fun v => divergence G flow v) hs
    have h2 : ((G.vertices.erase s).sum fun v => divergence G flow v) = divergence G flow t := by
      rw [sum_eq_single t]
      · intro v hv hvt
        exact hc v (mem_of_mem_erase hv) (ne_of_mem_erase hv) hvt
      · intro h; exact absurd (mem_erase.mpr ⟨hst.symm, ht⟩) h
    linarith
  refine ⟨⟨hrV, ht, hs, hst.symm, ⟨⟨sdiff_subset, ⟨s, mem_sdiff.mpr ⟨hs, hsX⟩⟩,
      fun h' => (mem_sdiff.mp h').2 htX⟩, mem_sdiff.mpr ⟨hs, hsX⟩⟩, ?_, ?_, ?_⟩, hdiv⟩
  · intro i hi
    have hi' : i < G.arcs.length := hlen ▸ hi
    have e1 : (reverseNetwork G).arcs[i]!.capacity = G.arcs[i]!.capacity := by
      simp [reverseNetwork, getElem!_def, List.getElem?_eq_getElem hi']
    rw [e1]
    exact hb i hi'
  · intro v hv hvt hvs
    rw [hdiv, hc v hv hvs hvt, neg_zero]
  · rw [hdiv, hts, neg_neg, hval, reverse_cut_complement G hV, Finset.sdiff_sdiff_eq_self hXV]
