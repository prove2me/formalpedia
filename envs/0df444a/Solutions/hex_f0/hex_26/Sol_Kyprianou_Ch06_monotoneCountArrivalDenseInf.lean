-- Prove2me | solution 1 for Kyprianou.Ch06.monotoneCountArrivalDenseInf
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-29T13:27:23.750071+00:00
-- url     : https://prove2.me/submissions/d638cfa4-8576-4a0b-a060-15a9f351f727

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (g : NNReal → Nat) (hg : Monotone g)
    (D : Set NNReal) (hdense : Dense D) :
    (⨅ q : D, if 0 < q.val ∧ 0 < g q.val then
      (q.val : WithTop NNReal) else ⊤) =
    sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t : NNReal | 0 < t ∧ 0 < g t}) := by
  set A : Set NNReal := {t : NNReal | 0 < t ∧ 0 < g t}
  apply le_antisymm
  · refine iInf_le_iff_forall_lt.mpr ?_
    intro b hb
    obtain ⟨y, hy, hyb⟩ := sInf_lt_iff.mp hb
    obtain ⟨t, ht, rfl⟩ := hy
    obtain ⟨s, hts, hsb⟩ : ∃ s : NNReal, t < s ∧ (s : WithTop NNReal) < b := by
      rcases eq_or_ne b ⊤ with hbtop | hbne
      · subst hbtop
        exact ⟨t + 1, lt_add_one t, WithTop.coe_lt_top (t + 1)⟩
      · obtain ⟨b₀, rfl⟩ := WithTop.ne_top_iff_exists.mp hbne
        have htb : t < b₀ := WithTop.coe_lt_coe.mp hyb
        obtain ⟨s, hts, hsb⟩ := exists_between htb
        exact ⟨s, hts, WithTop.coe_lt_coe.mpr hsb⟩
    obtain ⟨q, hqD, htq, hqs⟩ := hdense.exists_between hts
    refine ⟨⟨q, hqD⟩, ?_⟩
    have hqA : 0 < q ∧ 0 < g q :=
      ⟨lt_trans ht.1 htq, lt_of_lt_of_le ht.2 (hg htq.le)⟩
    show (if 0 < q ∧ 0 < g q then (q : WithTop NNReal) else ⊤) < b
    rw [if_pos hqA]
    exact lt_trans (WithTop.coe_lt_coe.mpr hqs) hsb
  · refine le_iInf ?_
    intro q
    by_cases hq : 0 < q.val ∧ 0 < g q.val
    · rw [if_pos hq]
      exact sInf_le (show (↑q.val : WithTop NNReal) ∈
        (fun t : NNReal => (t : WithTop NNReal)) '' A from ⟨q.val, hq, rfl⟩)
    · rw [if_neg hq]
      exact le_top
