-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.finite_extinction_equals_integer_zero_event
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:52:50.306931+00:00
-- url     : https://prove2.me/submissions/f466a56c-e83b-4911-b55a-47161f483fc0

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction extinctionProbability)

theorem solution {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x : Time)
    (hAbs : ∀ᵐ ω ∂Y.law x, ∀ s t : Time, s ≤ t →
      Y.process s ω = 0 → Y.process t ω = 0) :
    extinctionProbability Y x =
      Y.law x (⋃ n : ℕ, {ω | Y.process ((n : Time) + 1) ω = 0}) := by
  unfold extinctionProbability
  apply measure_congr
  filter_upwards [hAbs] with w hw
  apply propext
  change (extinction Y w < ⊤) ↔ w ∈ ⋃ n : ℕ, {ω | Y.process ((n : Time) + 1) ω = 0}
  constructor
  · intro h
    let S := {t : Mass | t ≠ ⊤ ∧ 0 < t ∧ Y.process t.toNNReal w = 0}
    have hS : S.Nonempty := by
      by_contra hn
      have he := Set.not_nonempty_iff_eq_empty.mp hn
      change sInf S < ⊤ at h
      simp [he] at h
    obtain ⟨r,hr⟩ := hS
    obtain ⟨n,hn⟩ := exists_nat_gt r.toNNReal
    apply Set.mem_iUnion.mpr
    refine ⟨n, hw r.toNNReal _ (hn.le.trans (le_add_of_nonneg_right zero_le_one)) hr.2.2⟩
  · intro h
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
    let r : Time := (n : Time) + 1
    have hr : (0 : Time) < r := by dsimp [r]; positivity
    have hrm : (r : Mass) ∈ {t : Mass | t ≠ ⊤ ∧ 0 < t ∧ Y.process t.toNNReal w = 0} := by
      simp only [mem_ofPred_eq, ENNReal.coe_pos, ENNReal.toNNReal_coe]
      exact ⟨ENNReal.coe_ne_top,hr,hn⟩
    exact lt_of_le_of_lt (sInf_le hrm) ENNReal.coe_lt_top
