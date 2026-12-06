-- Prove2me | solution 1 for ssc_d1_traversal_size
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:07.353549+00:00
-- url     : https://prove2.me/submissions/894c42ec-ba51-44c0-aed4-ff9bd7758442

import Definitions.hex_d6.hex_39.Def_SscModeEnumeration
import Theorems.hex_6a.hex_e3.Thm_ssc_d1_mode_count
import Theorems.hex_f9.hex_9b.Thm_ssc_d1_mode_prefixes
import Theorems.hex_fa.hex_0b.Thm_ssc_d1_visit_budget_sum
import Theorems.hex_ed.hex_3a.Thm_ssc_d1_stream_modes


theorem solution (v n g p : ℕ) (hg : 0 < g) (hp : 0 < p) (tier : Fin v → Fin n)
    (multiplicity : ∀ j, (Finset.univ.filter (fun i => tier i=j)).card ≤ g) :
    let ts := List.ofFn (fun i => (tier i).val)
    (Ssc.D1.prefixCount ts (p-1) : ℝ) ≤
      ((v:ℝ)+1)*Real.exp ((1+∑' h : ℕ, 1/((h:ℝ)+1)^2)*Real.sqrt ((g:ℝ)*p)) := by
  classical
  let ts := List.ofFn (fun i => (tier i).val)
  let valid := Finset.univ.filter (fun x : Fin v → Fin (p+1) =>
    Finset.univ.sum (fun i => ((tier i).val+1)*(x i).val) < p)
  have count := ssc_d1_visit_budget_sum hp (fun i => (tier i).val) (fun _ => (1:ℕ))
  rw [ssc_d1_stream_modes] at count
  have leaves : (Ssc.D1.exponentLists ts (p-1)).length = valid.card := by simpa [ts,valid] using count
  have nodes := ssc_d1_mode_prefixes ts (p-1)
  rw [leaves, show ts.length=v by simp [ts]] at nodes
  have entropy := ssc_d1_mode_count n g p hg hp tier valid multiplicity
    (fun x hx => Nat.le_of_lt ((Finset.mem_filter.mp hx).2))
  change (Ssc.D1.prefixCount ts (p-1) : ℝ) ≤ _
  calc
    _ ≤ ((v:ℝ)+1)*(valid.card:ℝ) := by exact_mod_cast nodes
    _ ≤ _ := mul_le_mul_of_nonneg_left entropy (by positivity)
