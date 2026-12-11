-- Prove2me | solution 1 for StableMatchingBounds.finiteEntropy_le_log_ncard_support
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:38:46.734308+00:00
-- url     : https://prove2.me/submissions/945487d4-1e44-40bc-8001-ef1b64d2eb74

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Set.Card
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Definitions.hex_49.hex_8b.Def_StableMatchingBounds_Preliminaries_FiniteEntropy
open scoped ENNReal
open StableMatchingBounds

theorem solution {α : Type*} (p : PMF α)
    (hFinite : p.support.Finite) :
    finiteEntropy p hFinite ≤ Real.log (p.support.ncard : ℝ) := by
  classical
  set S := hFinite.toFinset with hS
  have hcard : p.support.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card _ hFinite]
  have hne : S.Nonempty := by
    obtain ⟨a, ha⟩ := p.support_nonempty
    exact ⟨a, by simpa [hS] using ha⟩
  have hn : (0:ℝ) < S.card := by exact_mod_cast hne.card_pos
  have hsum : ∑ a ∈ S, (p a).toReal = 1 := by
    have h1 : ∑' a, p a = 1 := p.tsum_coe
    have h2 : ∑ a ∈ S, p a = 1 := by
      rw [← h1]; symm
      apply tsum_eq_sum
      intro b hb; by_contra h
      exact hb (by simpa [hS, PMF.mem_support_iff] using h)
    have := congrArg ENNReal.toReal h2
    rwa [ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a)] at this
  have hpos : ∀ a ∈ S, 0 < (p a).toReal := by
    intro a ha
    have : p a ≠ 0 := by simpa [hS, PMF.mem_support_iff] using ha
    exact ENNReal.toReal_pos this (PMF.apply_ne_top p a)
  unfold finiteEntropy
  rw [hcard]
  have key : ∀ a ∈ S, Real.negMulLog (p a).toReal ≤ (p a).toReal * Real.log S.card + (1 / S.card - (p a).toReal) := by
    intro a ha
    have hp := hpos a ha
    set q := (p a).toReal
    have h := Real.log_le_sub_one_of_pos (x := 1 / (S.card * q)) (by positivity)
    have e : Real.log (1 / (S.card * q)) = - Real.log q - Real.log S.card := by
      rw [one_div, Real.log_inv, Real.log_mul hn.ne' hp.ne']; ring
    rw [e] at h
    rw [Real.negMulLog]
    have := mul_le_mul_of_nonneg_left h hp.le
    have e2 : q * (1 / (↑S.card * q) - 1) = 1 / S.card - q := by field_simp
    nlinarith [this, e2]
  calc ∑ a ∈ S, Real.negMulLog (p a).toReal
      ≤ ∑ a ∈ S, ((p a).toReal * Real.log S.card + (1 / S.card - (p a).toReal)) := Finset.sum_le_sum key
    _ = Real.log S.card := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hsum]
      simp
      field_simp
      ring
