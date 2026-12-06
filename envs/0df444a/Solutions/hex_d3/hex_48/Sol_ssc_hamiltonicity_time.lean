-- Prove2me | solution 1 for ssc_hamiltonicity_time
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:48:17.809344+00:00
-- url     : https://prove2.me/submissions/90165119-b8d3-4125-a505-d605a16a177e

import Definitions.hex_28.hex_9f.Def_SscInputs
import Theorems.hex_53.hex_a6.Thm_ssc_ham_machine_budget
import Theorems.hex_e1.hex_f9.Thm_ssc_ham_total_cost

open Ssc
set_option maxHeartbeats 800000

theorem solution :
    ∃ (q : ℕ) (M : Ssc.Machine q) (c p n₀ : ℕ), 0 < c ∧ 4 ≤ n₀ ∧
      ∀ (n : ℕ) (edges : Ssc.Arcs n), ∃ t : ℕ,
        Ssc.HaltsUsing M (Ssc.encodeDigraph edges) (Ssc.hamAnswer edges)
          t (((Ssc.encodeDigraph edges).length + 2) ^ p) ∧
          (n₀ ≤ n → (t : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * Ssc.hamExponent n)) := by
  obtain ⟨q,M,c,p,_,run⟩ := ssc_ham_machine_budget
  obtain ⟨n0,large,threshold_⟩ := CoverGrowth.threshold
  refine ⟨q,M,400+2048*c+64*p,p,max 4 n0,by omega,le_max_left ..,?_⟩
  intro n E
  cases n with
  | zero =>
    let w := encodeDigraph E
    have dim := HamOriginal.dimensions E
    have h : ¬Hamiltonian HamOriginal.emptyOne := by
      rintro ⟨order,_,close⟩
      exact Finset.notMem_empty _ close
    have same : Hamiltonian HamOriginal.emptyOne ↔ Hamiltonian E := ⟨fun tour=>(h tour).elim,fun tour=>False.elim tour⟩
    have eq : hamAnswer HamOriginal.emptyOne=hamAnswer E := by
      funext x
      unfold hamAnswer
      rw [same]
    have fits : (0+1)*(0+1)≤w.length+2 := by omega
    obtain ⟨t,halt,_⟩ := run w (n:=0) HamOriginal.emptyOne dim.2 (by omega) fits (HamOriginal.normEmpty E)
    exact ⟨t,eq ▸ halt,by omega⟩
  | succ n =>
    obtain ⟨len,clean⟩ := HamOriginal.dimensions E
    let w := encodeDigraph E
    have direct : (n+1)*(n+1)≤w.length+2 := by dsimp only [w];omega
    have nodes : n+1≤w.length+2 := by dsimp only [w];omega
    obtain ⟨t,halt,budget⟩ := run w E clean nodes direct (HamOriginal.normPos E)
    refine ⟨t,halt,?_⟩
    intro above
    have past : n0≤n+1 := (le_max_right ..).trans above
    have realBudget : (t:ℝ)≤(((w.length+2:ℕ):ℝ)^p)*(HamOriginal.totalCost E c:ℝ) := by exact_mod_cast budget
    exact realBudget.trans (ssc_ham_total_cost E c p (large.trans past) (threshold_ _ past))
