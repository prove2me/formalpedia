-- Prove2me | solution 1 for SensitivityBaselineLossNumeric.exists_extra_branch
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:00:39.327028+00:00
-- url     : https://prove2.me/submissions/28d5ff7e-52e3-41f9-8169-380fd528b660

import Definitions.hex_96.hex_bd.Def_Sensitivity214439_Phase0_Solutions_BaselineLossNumeric
import Definitions.hex_6d.hex_b1.Def_Sensitivity214439_Phase0_Solutions_BaselineNumericProperties
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Range
import Mathlib.Tactic

namespace SensitivityBaselineLossNumeric
end SensitivityBaselineLossNumeric


/-! Mathematical coverage facts for the baseline loss certificate states. -/
open SensitivityBaselineLossNumeric


theorem _root_.solution (r : Recipe) (hmono : TargetMonotone r)
    (j : Fin 12) (s : State) (counts : ℕ → ℕ)
    (hreject : j.val < 11 → ¬ accepts r (nextRank j)
      (counts (r.soft (nextRank j))) (counts (r.hard (nextRank j))) s.a.val s.b.val) :
    ∃ branch : Fin 2, (j.val = 11 → branch.val = 0) ∧
      extraRequired r j s branch ≤ counts (extraCut r j branch)  := by
  by_cases hj : j.val = 11
  · refine ⟨0, fun _ => rfl, ?_⟩
    unfold extraRequired; rw [if_pos hj]; exact Nat.zero_le _
  have hlt : j.val < 11 := by omega
  have hr := hreject hlt
  by_cases hh : counts (r.hard (nextRank j)) = 0
  · refine ⟨0, fun _ => rfl, ?_⟩
    unfold extraRequired extraCut
    rw [if_neg hj, if_neg hj, if_pos (by rfl), if_pos (by rfl)]
    by_contra hc
    unfold acceptanceCount at hc
    have : ∃ f ∈ (List.range (r.allowance (nextRank j) + 1)).filter (fun f => decide (accepts r (nextRank j) f 0 s.a.val s.b.val)), counts (r.soft (nextRank j)) ≤ f := by
      by_contra hn
      push Not at hn
      have hsub : (List.range (r.allowance (nextRank j) + 1)).filter (fun f => decide (accepts r (nextRank j) f 0 s.a.val s.b.val)) ⊆ List.range (counts (r.soft (nextRank j))) :=
        fun x hx => List.mem_range.2 (hn x hx)
      have hnd := (List.nodup_range (n := r.allowance (nextRank j) + 1)).filter (fun f => decide (accepts r (nextRank j) f 0 s.a.val s.b.val))
      have := (hnd.subperm hsub).length_le
      rw [List.length_range] at this
      omega
    obtain ⟨f, hf, hcf⟩ := this
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hf
    obtain ⟨_, h1, _, h3, h4⟩ := hf
    have hm := hmono (nextRank j) _ _ hcf h1
    apply hr
    rw [hh]
    exact ⟨le_trans hcf h1, rfl, le_trans (Fin.le_def.1 hm.1) h3, le_trans (Fin.le_def.1 hm.2) h4⟩
  · refine ⟨1, fun h => absurd h hj, ?_⟩
    unfold extraRequired extraCut
    rw [if_neg hj, if_neg hj, if_neg (by decide), if_neg (by decide)]
    omega


