-- Prove2me | Theorems.hex_0b.hex_cd.Thm_Prove2MeSteinerbergerDelayPeriods_all_nonresonant_periods
-- name    : Prove2MeSteinerbergerDelayPeriods.all_nonresonant_periods
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:47:17.023592+00:00
-- url     : https://prove2.me/theorems/0bcd2d64-54b6-5cd8-b092-821822ee421e
-- title:
--   Smooth counterexamples at every nonresonant period
-- statement:
--   For every T>0 such that 1 is no integer multiple of T, there is a smooth real function of least positive period T with both signs and mean zero over a period. It solves the one-sided equation at every negative point, is no constant plus one sinusoidal mode, and has exactly two simple zeros per period. [Original source](https://www.impan.pl/shop/en/publication/transaction/download/product/91307#page=13) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-one-sided-delay-rigidity/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-one-sided-delay-rigidity/AUDIT.md)
-- source:
--   Stefan Steinerberger, A rigidity phenomenon for the Hardy–Littlewood maximal function, §3.1, https://www.impan.pl/shop/en/publication/transaction/download/product/91307#page=13

import Definitions.hex_fb.hex_b5.Def_Prove2MeSteinerbergerDelayPeriods

open Prove2MeSteinerbergerDelayPeriods

open scoped BigOperators

theorem Prove2MeSteinerbergerDelayPeriods.all_nonresonant_periods (T : ℝ) (hT : 0 < T) (hNR : ¬ Resonant T) :
    ∃ f : ℝ → ℝ, (∀ k : ℕ, ContDiff ℝ k f) ∧
      IsLeast {s | 0 < s ∧ Function.Periodic f s} T ∧
      (∃ x, f x < 0) ∧ (∃ x, 0 < f x) ∧ (∫ x in (0 : ℝ)..T, f x)=0 ∧
      OneSided f ∧ ¬ Sinusoid f ∧
      Set.ncard {x | x ∈ Set.Ico 0 T ∧ f x=0}=2 ∧
      ∀ x, f x=0 → deriv f x ≠ 0 := by sorry
