-- Prove2me | solution 1 for WinningLimitAverage.noAlphaDominatingCommitteeProfile
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:03:15.243218+00:00
-- url     : https://prove2.me/submissions/1b208588-b662-4ead-a3b0-3534de5012e8

import Mathlib
import Theorems.hex_bb.hex_e7.Thm_WinningLimitAverage_alphaDominatingThresholdManyCandidates

namespace WinningLimitAverage
open Filter Topology

theorem exists_not_of_icProb_lt_one {n m : ℕ} (E : Profile n m → Prop) (h : icProb n m E < 1) :
    ∃ P, ¬ E P := by
  classical
  by_contra hcon
  push_neg at hcon
  have hfull : (Finset.univ.filter E) = Finset.univ := by
    apply Finset.filter_true_of_mem; intro P _; exact hcon P
  have hpos : (0 : ℝ) < (Fintype.card (Profile n m) : ℝ) := by
    have : 0 < Fintype.card (Profile n m) := Fintype.card_pos_iff.2 ⟨fun _ => 1⟩
    exact_mod_cast this
  unfold icProb at h
  rw [hfull, Finset.card_univ, div_self hpos.ne'] at h
  exact lt_irrefl _ h

theorem noAlphaDominatingCommitteeProfile_aux (α : ℝ) (k : ℕ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hk : 0 < k) (hα : ((k : ℝ) - 1) / (2 * k) < α) :
    ∃ n m : ℕ, k ≤ m ∧ ∃ P : Profile n m,
      ∀ S : Finset (Fin m), S.card = k → ¬ IsAlphaDominating P α S := by
  obtain ⟨N, hN⟩ := alphaDominatingThresholdManyCandidates k hk α hα0 hα1
  have hlim := (hN (N + 1) (Nat.lt_succ_self N)).2 hα
  obtain ⟨m, hm⟩ := eventually_atTop.1
    ((eventually_ge_atTop k).and (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))))
  obtain ⟨hkm, hlt⟩ := hm m le_rfl
  obtain ⟨P, hP⟩ := exists_not_of_icProb_lt_one _ hlt
  refine ⟨N + 1, m, hkm, P, fun S hS hdom => hP ⟨S, hS, hdom⟩⟩

end WinningLimitAverage

theorem solution (α : ℝ) (k : ℕ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hk : 0 < k) (hα : ((k : ℝ) - 1) / (2 * k) < α) :
    ∃ n m : ℕ, k ≤ m ∧ ∃ P : WinningLimitAverage.Profile n m,
      ∀ S : Finset (Fin m), S.card = k → ¬ WinningLimitAverage.IsAlphaDominating P α S :=
  WinningLimitAverage.noAlphaDominatingCommitteeProfile_aux α k hα0 hα1 hk hα
