-- Prove2me | solution 1 for IncentInfoAcq.etaInv_finite
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:40:18.114996+00:00
-- url     : https://prove2.me/submissions/2d7be08c-94ad-4642-a8a2-1ea777bd7695

import Mathlib
import Definitions.hex_2b.hex_8f.Def_IncentInfoAcq_SignalDensity
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity


open IncentInfoAcq MeasureTheory Set Filter Topology

theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) :
    (∃ δ > 0, ∀ x ∈ Set.Ioo 0 δ, eta ϕ x < 1) ∧ (∃ x > 0, 1 < eta ϕ x) ∧ 0 < etaInv ϕ 1 := by
  obtain ⟨hc, hn, hi, hmass, he, hm⟩ := hϕ
  have h0 : 0 < ϕ 0 := by
    by_contra! h
    have hz : ϕ = fun _ => 0 := by
      funext x
      have ha : ϕ |x| = ϕ x := by rcases le_total 0 x with h|h <;> simp [abs_of_nonneg, abs_of_nonpos, h, he]
      exact le_antisymm (ha.ge.trans ((hm (by simp : (0 : ℝ) ∈ Ici 0) (abs_nonneg x) (abs_nonneg x)).trans h)) (hn x)
    simp [hz] at hmass
  have hcont : ContinuousAt (etaReal ϕ) 0 :=
    (continuousAt_id.neg.mul (hc.continuous_deriv le_rfl).continuousAt).div hc.continuous.continuousAt h0.ne'
  have hsmall : ∀ᶠ x in 𝓝 (0 : ℝ), eta ϕ x < 1 := by
    filter_upwards [hc.continuous.continuousAt.eventually (lt_mem_nhds h0),
      hcont.eventually (gt_mem_nhds (show etaReal ϕ 0 < 1 by simp [etaReal]))] with x hx hx'
    change 0 < ϕ x at hx
    rw [eta, if_neg hx.ne', ← EReal.coe_one, EReal.coe_lt_coe_iff]
    exact hx'
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hsmall
  have hlarge : ∃ x > 0, 1 < eta ϕ x := by
    by_contra! h
    have hp (x : ℝ) (hx : 0 < x) : 0 < ϕ x := by
      refine (hn x).lt_of_ne ?_
      intro hh
      have hh' := h x hx
      rw [eta, if_pos hh.symm] at hh'
      exact (not_lt_of_ge hh') (by exact EReal.coe_lt_top 1)
    have hd (x : ℝ) := (hasDerivAt_id' x).mul ((hc.differentiable one_ne_zero x).hasDerivAt)
    have hmono : MonotoneOn (fun x => x * ϕ x) (Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) (continuous_id.mul hc.continuous).continuousOn
      · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
      intro x hx
      have hx' : 0 < x := lt_of_lt_of_le zero_lt_one (interior_subset hx : x ∈ Ici (1 : ℝ))
      have heq := h x hx'
      rw [eta, if_neg (hp x hx').ne', ← EReal.coe_one, EReal.coe_le_coe_iff, etaReal] at heq
      erw [(hd x).deriv]
      linarith [(div_le_iff₀ (hp x hx')).mp heq]
    apply not_integrableOn_Ici_inv (a := 1)
    apply (hi.div_const (ϕ 1)).integrableOn.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx' : 0 < x := lt_of_lt_of_le zero_lt_one hx
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx'), inv_eq_one_div, div_le_div_iff₀ hx' (hp 1 zero_lt_one)]
    simpa [mul_comm] using hmono (by simp : (1 : ℝ) ∈ Ici 1) hx hx
  refine ⟨⟨δ,hδ, fun x hx => hball (by simpa [Real.dist_eq, abs_of_pos hx.1] using hx.2)⟩, hlarge, ?_⟩
  obtain ⟨x,hx,hx'⟩ := hlarge
  refine hδ.trans_le (le_csInf ⟨x,hx.le,by simpa using hx'⟩ ?_)
  rintro y ⟨hy,hy'⟩
  by_contra! h
  exact (not_lt_of_ge (hball (y := y) (by simpa [Real.dist_eq, abs_of_nonneg hy] using h)).le) (by simpa using hy')
