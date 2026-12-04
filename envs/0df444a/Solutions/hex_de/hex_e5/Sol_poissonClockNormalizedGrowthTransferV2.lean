-- Prove2me | solution 1 for poissonClockNormalizedGrowthTransferV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:51:14.019435+00:00
-- url     : https://prove2.me/submissions/3b632d7c-a8c4-4712-8f59-5028cdf3f6b0

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic
open Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem solution
    (A : Nat → Real) (count : NNReal → Nat) (arrival : Nat → NNReal)
    (g r : NNReal → Real) (c K : Real) (hc : 0<c)
    (hcount : Tendsto count atTop atTop) (hArrival : Tendsto arrival atTop atTop)
    (hsample : ∀ n, count (arrival n) = n)
    (hg : ∀ᶠ t in atTop, c ≤ g t)
    (hr : ∀ᶠ t in atTop, |r t| ≤ K) :
    let Y := fun t => g t * A (count t) + r t
    (Tendsto A atTop atBot → Tendsto Y atTop atBot) ∧
    ((∀ a : Real, ∀ N : Nat, ∃ n≥N, a < A n) →
      ∀ a : Real, ∀ T : NNReal, ∃ t≥T, a < Y t) := by
  let Y := fun t => g t * A (count t) + r t
  change (Tendsto A atTop atBot → Tendsto Y atTop atBot) ∧ _
  constructor
  · intro hA
    refine tendsto_atBot.2 fun b => ?_
    have hsmall : ∀ᶠ t in atTop, A (count t) ≤ min 0 ((b-K)/c) :=
      (tendsto_atBot.1 (hA.comp hcount)) _
    filter_upwards [hsmall,hg,hr] with t ha hgt hrt
    have hr0 : r t ≤ K := (le_abs_self _).trans hrt
    have ha0 : A (count t) ≤ 0 := ha.trans (min_le_left _ _)
    have haK : c*A (count t) ≤ b-K := by
      have ht := (le_div_iff₀ hc).mp (ha.trans (min_le_right _ _))
      simpa only [mul_comm] using ht
    have hle : g t * A (count t) ≤ c*A (count t) :=
      mul_le_mul_of_nonpos_right hgt ha0
    change g t * A (count t) + r t ≤ b
    linarith
  · intro hA b R
    have hG : ∀ᶠ n in atTop, c ≤ g (arrival n) := hArrival.eventually hg
    have hR : ∀ᶠ n in atTop, |r (arrival n)| ≤ K := hArrival.eventually hr
    have hT : ∀ᶠ n in atTop, R ≤ arrival n := (tendsto_atTop.1 hArrival) R
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hG.and (hR.and hT))
    obtain ⟨n,hn,hAn⟩ := hA (max 0 ((b+K)/c)) N
    obtain ⟨hG', hR', hT'⟩ := hN n hn
    refine ⟨arrival n,hT',?_⟩
    have hr0 : -K ≤ r (arrival n) := (abs_le.mp hR').1
    have ha0 : 0 < A n := (le_max_left _ _).trans_lt hAn
    have haK : b+K < c*A n := by
      have ht := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hAn)
      simpa only [mul_comm] using ht
    have hle : c*A n ≤ g (arrival n)*A n := mul_le_mul_of_nonneg_right hG' ha0.le
    change b < g (arrival n)*A (count (arrival n)) + r (arrival n)
    rw [hsample]
    linarith

