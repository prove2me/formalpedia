-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.DagCheck.netOK_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:26:36.115973+00:00
-- url     : https://prove2.me/submissions/131f83ae-a6aa-45a0-a6b0-3184b79625b7

import Theorems.hex_e8.hex_e3.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_dagOK_iff
import Theorems.hex_b5.hex_8d.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_bf_spec

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.DagCheck

theorem solution (G : Network) (hV : 0 < G.vertices) (hP : 0 < G.players) :
    netOK (dataOf G) = true ↔ NetworkValid G ∧ NetworkDAG G ∧ NetworkSimple G := by
  have hE : ∀ e : Fin G.edges, (dataOf G).2.1.getD e.val (0, 0, 0) =
      ((G.tail e).val, (G.head e).val, G.alpha e) := by
    intro e; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]
  have hPl : ∀ i : Fin G.players, (dataOf G).2.2.getD i.val (0, 0) =
      ((G.source i).val, (G.sink i).val) := by
    intro i; rw [List.getD_eq_getElem _ _ (by simp [dataOf])]; simp [dataOf]
  have hnE : nE (dataOf G) = G.edges := by simp [nE, dataOf]
  have hnP : nP (dataOf G) = G.players := by simp [nP, dataOf]
  have halpha : alphaOK (dataOf G) = true ↔ ∀ e, 0 ≤ G.alpha e := by
    simp only [alphaOK, List.all_eq_true, List.mem_range, decide_eq_true_eq, hnE]
    constructor
    · intro h e; have := h e.val e.isLt; simp only [eA] at this; rw [hE e] at this; exact this
    · intro h e he; have := h ⟨e, he⟩; simp only [eA]; rw [hE ⟨e, he⟩]; exact this
  have hsimple : simpleOK (dataOf G) = true ↔ NetworkSimple G := by
    simp only [simpleOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
      Bool.not_eq_true', Bool.and_eq_false_iff, hnE]
    constructor
    · intro h e f ht hh
      rcases h e.val e.isLt f.val f.isLt with h1 | h1
      · exact Fin.ext h1
      · simp only [eT, eH, hE e, hE f, ht, hh, beq_self_eq_true, Bool.true_eq_false,
          or_self] at h1
    · intro h e he f hf
      by_cases hef : e = f
      · left; exact hef
      · right
        by_contra hc
        simp only [eT, eH, hE ⟨e, he⟩, hE ⟨f, hf⟩, not_or, Bool.not_eq_false, beq_iff_eq] at hc
        exact hef (congrArg Fin.val (h ⟨e, he⟩ ⟨f, hf⟩ (Fin.ext hc.1) (Fin.ext hc.2)))
  have hreach : NetworkDAG G → (reachOK (dataOf G) = true ↔ ∀ i, ∃ es, IsPath G i es) := by
    intro hD
    simp only [reachOK, List.all_eq_true, List.mem_range, decide_eq_true_eq, hnP]
    constructor
    · intro h i
      have h0 := h i.val i.isLt
      simp only [pS, pT, hPl i] at h0
      obtain ⟨es, hes, -⟩ := (bf_spec G hD (fun _ => 0) 1 1 i).2 (by rw [h0]; exact Nat.one_pos)
      exact ⟨es, hes⟩
    · intro h i hi
      obtain ⟨es, hes⟩ := h ⟨i, hi⟩
      have := (bf_spec G hD (fun _ => 0) 1 1 ⟨i, hi⟩).1 es hes
      simp only [pS, pT, hPl ⟨i, hi⟩]
      simpa using this
  simp only [netOK, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨ha, hs⟩, hd⟩, hr⟩
    have hD := (dagOK_iff G).1 hd
    exact ⟨⟨hP, hV, halpha.1 ha, (hreach hD).1 hr⟩, hD, hsimple.1 hs⟩
  · rintro ⟨⟨-, -, ha, hr⟩, hD, hs⟩
    exact ⟨⟨⟨halpha.2 ha, hsimple.2 hs⟩, (dagOK_iff G).2 hD⟩, (hreach hD).2 hr⟩
