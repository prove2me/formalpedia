-- Prove2me | solution 1 for SixFlow.Tutte.lift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:55:45.747609+00:00
-- url     : https://prove2.me/submissions/c0d79375-1975-4c6e-82a3-0811a5f7d4f9

module
public import Mathlib
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte
public import Theorems.hex_2a.hex_d3.Thm_SixFlow_Tutte_sum_ex
public import Theorems.hex_47.hex_62.Thm_SixFlow_Tutte_sum_ex_set
public import Theorems.hex_31.hex_d8.Thm_SixFlow_Tutte_exists_good
public import Theorems.hex_0e.hex_ec.Thm_SixFlow_Tutte_dvd_ex
public import Theorems.hex_6d.hex_a8.Thm_SixFlow_Tutte_augment

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.Tutte
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
namespace SixFlow.Tutte
theorem _root_.solution {k : ℕ} (hk : 0 < k) (φ : G.Dart → ZMod k) (ha : ∀ d, φ d.symm = -φ d)
    (hn : ∀ d, φ d ≠ 0) (hc : ∀ v, ∑ d ∈ univ.filter (fun d : G.Dart ↦ d.fst = v), φ d = 0) :
    ∃ ψ : G.Dart → ℤ, ((∀ d, ψ d.symm = -ψ d) ∧ (∀ d, ψ d ≠ 0 ∧ |ψ d| < k) ∧
      ∀ v, ∑ d ∈ univ.filter (fun d : G.Dart ↦ d.fst = v), ψ d = 0) ∧
      ∀ d, (ψ d : ZMod k) = φ d := by
  have hex : ∃ n, ∃ ψ, Good k φ ψ ∧ pot ψ = n := by
    obtain ⟨ψ, hψ⟩ := exists_good hk φ ha
    exact ⟨_, ψ, hψ, rfl⟩
  obtain ⟨ψ, hψ, hpot⟩ := Nat.find_spec hex
  have hmin : ∀ ψ', Good k φ ψ' → ¬ pot ψ' < pot ψ := by
    intro ψ' hψ' hlt
    rw [hpot] at hlt
    exact Nat.find_min hex hlt ⟨ψ', hψ', rfl⟩
  have hzero : ∀ v, ex ψ v = 0 := by
    by_contra hne
    push_neg at hne
    obtain ⟨s, hs⟩ : ∃ s, 0 < ex ψ s := by
      by_contra hall
      push_neg at hall
      obtain ⟨v, hv⟩ := hne
      have h1 := sum_ex ψ hψ.1
      have h2 : ∑ w, ex ψ w < 0 :=
        sum_neg' (fun w _ => hall w) ⟨v, mem_univ _, lt_of_le_of_ne (hall v) hv⟩
      omega
    set R : Finset V := univ.filter fun v => ∃ p : G.Walk s v, ∀ d ∈ p.darts, 0 < ψ d with hR
    by_cases hneg : ∃ t ∈ R, ex ψ t < 0
    · obtain ⟨t, htR, ht⟩ := hneg
      obtain ⟨p, hp⟩ := (mem_filter.mp htR).2
      obtain ⟨ψ', hψ', hlt⟩ := augment hψ (dvd_ex hψ hc) p.bypass p.bypass_isPath
        (fun d hd => hp d (Walk.darts_bypass_subset_darts p hd)) hs ht
      exact hmin ψ' hψ' hlt
    · push_neg at hneg
      have hsR : s ∈ R := mem_filter.mpr ⟨mem_univ _, Walk.nil, by simp⟩
      have h1 : 0 < ∑ v ∈ R, ex ψ v := by
        rw [← add_sum_erase R _ hsR]
        have : 0 ≤ ∑ v ∈ R.erase s, ex ψ v := sum_nonneg fun v hv => hneg v (mem_of_mem_erase hv)
        omega
      have h2 : ∑ v ∈ R, ex ψ v ≤ 0 := by
        rw [sum_ex_set ψ hψ.1 R]
        refine sum_nonpos fun d hd => ?_
        obtain ⟨hfR, hsnR⟩ := (mem_filter.mp hd).2
        by_contra hpos
        push_neg at hpos
        apply hsnR
        obtain ⟨p, hp⟩ := (mem_filter.mp hfR).2
        refine mem_filter.mpr ⟨mem_univ _, p.concat d.adj, fun d' hd' => ?_⟩
        rw [Walk.darts_concat, List.concat_eq_append, List.mem_append] at hd'
        rcases hd' with hd' | hd'
        · exact hp d' hd'
        · rw [List.mem_singleton] at hd'
          rw [hd']
          exact hpos
      omega
  refine ⟨ψ, ⟨hψ.1, fun d => ⟨fun h0 => hn d ?_, hψ.2.2 d⟩, hzero⟩, hψ.2.1⟩
  rw [← hψ.2.1 d, h0, Int.cast_zero]
end SixFlow.Tutte
