-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.arc_max_flow_min_cut
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:42:53.19413+00:00
-- url     : https://prove2.me/submissions/bb81da9a-2b86-4ece-82b7-a33279eca557

import Theorems.hex_04.hex_ba.Thm_ChenCapacityTerminals_Exact_exists_lawfulExactOracle
import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace CCTMFMC

lemma div_sum_arcs (G : Network) (flow : ℕ → ℝ) (A : Finset ℕ) :
    (A.sum fun v => divergence G flow v) =
      ∑ i : Fin G.arcs.length, ((if G.incidence.tail i ∈ A then flow i else 0) -
        (if G.incidence.head i ∈ A then flow i else 0)) := by
  unfold divergence
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_sub_distrib, sum_ite_eq, sum_ite_eq]

lemma cut_fin (G : Network) (A X : Finset ℕ) :
    weight G A X = ∑ i : Fin G.arcs.length,
      (if (G.arcs.get i).tail ∈ A ∧ (G.arcs.get i).head ∈ X then (G.arcs.get i).capacity else 0) := by
  unfold weight
  rw [← Fin.sum_univ_fun_getElem]
  rfl

end CCTMFMC

open CCTMFMC in
theorem solution (G : Network) (hV : G.Valid) (s t : ℕ) (hs : s ∈ G.vertices) (ht : t ∈ G.vertices)
    (hst : s ≠ t) :
    -- the maximum value of an arc-indexed s-t flow equals the minimum s-t cut value
    ∃ val : ℝ,
      IsGreatest {x : ℝ | ∃ flow : ℕ → ℝ,
        (∀ i < G.arcs.length, 0 ≤ flow i ∧ flow i ≤ G.arcs[i]!.capacity) ∧
        (∀ v ∈ G.vertices, v ≠ s → v ≠ t → divergence G flow v = 0) ∧
        divergence G flow s = x} val ∧
      IsLeast {c : ℝ | ∃ Y, PairSide G s t Y ∧ cut G Y = c} val := by
  classical
  set V := G.vertices with hVdef
  set m := G.arcs.length
  set a : Fin m → Arc := fun i => G.arcs.get i with ha
  have hcap : ∀ i : Fin m, G.arcs[(i : ℕ)]! = a i := by
    intro i; simp only [a, getElem!_def, List.getElem?_eq_getElem i.2]; rfl
  have hend : ∀ i : Fin m, (a i).tail ∈ V ∧ (a i).head ∈ V := by
    intro i; exact ⟨(hV _ (List.get_mem _ _)).1, (hV _ (List.get_mem _ _)).2.1⟩
  -- weak duality for every feasible flow and every s-t side
  have weak : ∀ flow : ℕ → ℝ, (∀ i < m, 0 ≤ flow i ∧ flow i ≤ G.arcs[i]!.capacity) →
      (∀ v ∈ V, v ≠ s → v ≠ t → divergence G flow v = 0) →
      ∀ Y, PairSide G s t Y → divergence G flow s ≤ cut G Y := by
    intro flow hb hc
    have hb' : ∀ i : Fin m, 0 ≤ flow i ∧ flow i ≤ (a i).capacity := by
      intro i; rw [← hcap i]; exact hb i i.2
    rintro Y ⟨⟨hYV, -, hsY⟩, htY⟩
    have h1 : ((V \ Y).sum fun v => divergence G flow v) = divergence G flow s := by
      rw [sum_eq_single s]
      · intro v hv hvs
        obtain ⟨hvV, hvY⟩ := mem_sdiff.mp hv
        exact hc v hvV hvs (fun h => hvY (h ▸ htY))
      · intro h; exact absurd (mem_sdiff.mpr ⟨hs, hsY⟩) h
    have hsplit : divergence G flow s =
        (∑ i : Fin m, if (a i).tail ∈ V \ Y ∧ (a i).head ∈ Y then flow i else 0) -
        (∑ i : Fin m, if (a i).tail ∈ Y ∧ (a i).head ∈ V \ Y then flow i else 0) := by
      rw [← h1, div_sum_arcs, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      obtain ⟨h1, h2⟩ := hend i
      show ((if (a i).tail ∈ V \ Y then flow i else 0) - (if (a i).head ∈ V \ Y then flow i else 0)) = _
      simp only [mem_sdiff]
      by_cases ht' : (a i).tail ∈ Y <;> by_cases hh : (a i).head ∈ Y <;> simp [ht', hh, h1, h2]
    rw [hsplit, show cut G Y = _ from cut_fin G (V \ Y) Y]
    have hP : (∑ i : Fin m, if (a i).tail ∈ V \ Y ∧ (a i).head ∈ Y then flow i else 0) ≤
        ∑ i : Fin m, if (a i).tail ∈ V \ Y ∧ (a i).head ∈ Y then (a i).capacity else 0 := by
      apply sum_le_sum; intro i _; split_ifs
      · exact (hb' i).2
      · exact le_refl 0
    have hQ : 0 ≤ ∑ i : Fin m, if (a i).tail ∈ Y ∧ (a i).head ∈ V \ Y then flow i else 0 := by
      apply sum_nonneg; intro i _; split_ifs
      · exact (hb' i).1
      · exact le_refl 0
    linarith
  -- a lawful oracle answer realizes equality
  obtain ⟨O, hO⟩ := exists_lawfulExactOracle
  obtain ⟨-, hF⟩ := hO ⟨G, s, t⟩ ⟨hV, hs, ht, hst⟩
  obtain ⟨-, -, -, -, hX, hb, hc, hval⟩ := hF
  refine ⟨cut G (O ⟨G, s, t⟩).shore, ⟨⟨_, hb, hc, hval⟩, ?_⟩, ⟨⟨_, hX, rfl⟩, ?_⟩⟩
  · rintro x ⟨flow, hb', hc', rfl⟩
    exact weak flow hb' hc' _ hX
  · rintro c ⟨Y, hY, rfl⟩
    rw [← hval]
    exact weak _ hb hc Y hY
