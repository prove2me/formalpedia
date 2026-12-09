-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.convexDerivativeBoundaryCriterion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:58:44.306006+00:00
-- url     : https://prove2.me/submissions/043eb0c5-0b1d-47a0-a2ca-e0eeda579e1d

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Data.EReal.Basic
import Mathlib.Tactic

open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (g f : ℝ → ℝ) (θ p b : ℝ) (hp : 0 < p) (hb : 0 ≤ b)
    (hC : ContinuousOn g (Ici 0))
    (hD : ∀ x > 0, HasDerivAt g (θ*g x-p*f x) x)
    (hSC : StrictConvexOn ℝ (Ici 0) g)
    (hB : IsMinOn g (Ici 0) b) :
    0 < b ↔ ((θ*g 0/p : ℝ) : EReal) <
      Filter.liminf (fun y => (f y : EReal)) (𝓝[>] (0 : ℝ)) := by
  let A := θ*g 0/p
  let E := Filter.liminf (fun y => (f y : EReal)) (𝓝[>] (0 : ℝ))
  have hT : Tendsto (fun x : ℝ => θ*g x/p) (𝓝[>] (0 : ℝ)) (𝓝 A) :=
    (((hC 0 (by simp)).mono Ioi_subset_Ici_self).const_mul θ).div_const p
  have hMon : MonotoneOn (deriv g) (Ioi 0) :=
    (hSC.convexOn.subset Ioi_subset_Ici_self (convex_Ioi 0)).monotoneOn_deriv
      (fun x hx => (hD x hx).differentiableAt)
  have hMVT (x : ℝ) (hx : 0 < x) :
      ∃ y ∈ Ioo 0 x, deriv g y = (g x-g 0)/x := by
    simpa only [sub_zero] using exists_deriv_eq_slope g hx
      (hC.mono Icc_subset_Ici_self)
      (fun y hy => (hD y hy.1).differentiableAt.differentiableWithinAt)
  change 0 < b ↔ (A : EReal) < E
  constructor
  · intro hb'
    have hLess : g b < g 0 := by
      refine lt_of_le_of_ne (hB (by simp)) ?_
      intro he
      have hB0 : IsMinOn g (Ici 0) 0 := by
        intro x hx
        have hle : g b ≤ g x := hB hx
        rwa [he] at hle
      exact hb'.ne' (hSC.eq_of_isMinOn hB hB0 hb (by simp))
    obtain ⟨y, hy, hyD⟩ := hMVT b hb'
    have hyNeg : deriv g y < 0 := by rw [hyD]; exact div_neg_of_neg_of_pos (sub_neg.mpr hLess) hb'
    let δ := -deriv g y/(2*p)
    have hδ : 0 < δ := div_pos (neg_pos.mpr hyNeg) (by positivity)
    have hδEq : 2*p*δ = -deriv g y := by dsimp [δ]; field_simp [hp.ne']
    have hE1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), A-δ < θ*g s/p :=
      hT.eventually (Ioi_mem_nhds (sub_lt_self _ hδ))
    have hE2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 y :=
      (nhdsGT_basis (0 : ℝ)).mem_of_mem hy.1
    have H : ∀ᶠ s in 𝓝[>] (0 : ℝ), ((A+δ : ℝ) : EReal) ≤ (f s : EReal) := by
      filter_upwards [hE1,hE2] with s hAs hs
      have h1 := hMon (show s ∈ Ioi 0 from hs.1) (show y ∈ Ioi 0 from hy.1) hs.2.le
      rw [(hD s hs.1).deriv] at h1
      have h2 := (lt_div_iff₀ hp).mp hAs
      apply EReal.coe_le_coe_iff.mpr
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr h) hp]
    exact (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hδ)).trans_le
      (le_liminf_of_le (by isBoundedDefault) H)
  · intro hAE
    obtain ⟨C,hAC,hCE⟩ := EReal.exists_between_coe_real hAE
    have hE1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (C : EReal) < (f s : EReal) :=
      eventually_lt_of_lt_liminf hCE
    have hE2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), θ*g s/p < C :=
      hT.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mp hAC))
    have hE : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s → deriv g s < 0 := by
      filter_upwards [hE1,hE2] with s hf hg hs
      rw [(hD s hs).deriv]
      have h1 := (div_lt_iff₀ hp).mp hg
      have h2 := mul_lt_mul_of_pos_right (EReal.coe_lt_coe_iff.mp hf) hp
      nlinarith
    obtain ⟨d,hd,hinterval⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hE
    let x := d/2
    have hx : 0 < x := half_pos hd
    obtain ⟨y,hy,hyD⟩ := hMVT x hx
    have hyNeg := hinterval (show y ∈ Ioo 0 d from
      ⟨hy.1, hy.2.trans (half_lt_self hd)⟩) hy.1
    rw [hyD] at hyNeg
    have hdiff : g x < g 0 := by linarith [(div_lt_iff₀ hx).mp hyNeg]
    rcases hb.eq_or_lt with rfl | hb'
    · exact (hdiff.not_ge (hB hx.le)).elim
    · exact hb'
