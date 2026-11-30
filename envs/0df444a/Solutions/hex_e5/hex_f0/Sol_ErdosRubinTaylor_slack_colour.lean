-- Prove2me | solution 1 for ErdosRubinTaylor.slack_colour
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:06:30.33515+00:00
-- url     : https://prove2.me/submissions/97bc6a7c-7050-4b9b-bd54-4f1824591bf7

module
public import Mathlib
public import Definitions.hex_e3.hex_2f.Def_ChoosabilityLib_ERTBasic
public import Theorems.hex_9d.hex_aa.Thm_ErdosRubinTaylor_SConn_rtg
public import Theorems.hex_2e.hex_90.Thm_ErdosRubinTaylor_dIn_eq
public import Theorems.hex_ea.hex_67.Thm_ErdosRubinTaylor_greedy_list
public import Theorems.hex_73.hex_56.Thm_ErdosRubinTaylor_exists_rank

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*}
variable [Fintype V]
namespace ErdosRubinTaylor
theorem _root_.solution {C : Type*} [Nonempty C] (G : SimpleGraph V) (T : Set V)
    (hT : SConn G T) {w0 : V} (hw0 : w0 ∈ T) (L : V → Finset C)
    (hL : ∀ v ∈ T, dIn G T v ≤ (L v).card) (hw : dIn G T w0 < (L w0).card) :
    ColIn G T L := by
  classical
  have hnear : ∀ v ∈ T, ∃ n, near G T {w0} n v := by
    intro v hv
    have key : ∀ a, Relation.ReflTransGen (adjIn G T) a w0 → ∃ n, near G T {w0} n a := by
      intro a ha
      induction ha using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨0, rfl⟩
      | head hab _ ih =>
        obtain ⟨n, hn⟩ := ih
        exact ⟨n + 1, _, hab.2.1, hab.2.2, hn⟩
    exact key v (hT.rtg hv hw0)
  obtain ⟨r, hr⟩ := exists_rank G T {w0} hnear
  obtain ⟨g, hg1, hg2⟩ := greedy_list G L r (univ.filter (· ∈ T)) (by
    intro w hw'
    simp only [mem_filter, mem_univ, true_and] at hw'
    by_cases hww : w = w0
    · subst hww
      have h1 : (univ.filter (fun u => u ∈ univ.filter (· ∈ T) ∧ G.Adj w u ∧ r w ≤ r u)).card ≤
          (univ.filter (fun u => u ∈ T ∧ G.Adj w u)).card := by
        apply card_le_card
        intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact ⟨hu.1, hu.2.1⟩
      rw [← dIn_eq] at h1
      omega
    · obtain ⟨u0, hu0T, hwu0, hru0⟩ := hr w hw' hww
      have hsub : univ.filter (fun u => u ∈ univ.filter (· ∈ T) ∧ G.Adj w u ∧ r w ≤ r u) ⊆
          (univ.filter (fun u => u ∈ T ∧ G.Adj w u)).erase u0 := by
        intro u hu
        simp only [mem_filter, mem_univ, true_and, mem_erase] at hu ⊢
        refine ⟨?_, hu.1, hu.2.1⟩
        rintro rfl; omega
      have h1 := card_le_card hsub
      have hmem : u0 ∈ univ.filter (fun u => u ∈ T ∧ G.Adj w u) := by simp [hu0T, hwu0]
      rw [card_erase_of_mem hmem, ← dIn_eq] at h1
      have hpos : 0 < dIn G T w := by rw [dIn_eq]; exact card_pos.2 ⟨u0, hmem⟩
      have := hL w hw'
      omega)
  exact ⟨g, fun v hv => hg1 v (by simpa using hv),
    fun u hu v hv h => hg2 u (by simpa using hu) v (by simpa using hv) h⟩
end ErdosRubinTaylor
