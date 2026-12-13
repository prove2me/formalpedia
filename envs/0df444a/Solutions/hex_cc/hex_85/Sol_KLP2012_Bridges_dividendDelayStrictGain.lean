-- Prove2me | solution 1 for KLP2012.Bridges.dividendDelayStrictGain
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:30:23.250344+00:00
-- url     : https://prove2.me/submissions/0dacccf4-66e7-4104-bc75-89e5bcd9b4a2

import Mathlib
open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u : ℝ → ℝ) (z : Ω → ℝ) (a b h : ℝ) (hh : 0<h)
    (hSlope : ∀ y∈Icc a b, HasDerivAt u (deriv u y) y ∧ 1+h≤deriv u y)
    (q δ t : ℝ) (hδ : 0<δ) (ht : 0<t)
    (C D E : Ω → ℝ) (G : Set Ω) (hG : MeasurableSet G)
    (hWin : 1 < (P.real G)*Real.exp (-q*t)*(1+h))
    (hCI : Integrable C P) (hDI : Integrable D P) (hEI : Integrable E P)
    (hCost : (∫ ω,C ω ∂P) ≤ δ*t)
    (hMono : ∀ ω, E ω≤D ω)
    (hGood : ∀ ω∈G,z ω-δ*t∈Icc a b ∧ z ω∈Icc a b ∧
      D ω-E ω=Real.exp (-q*t)*(u (z ω)-u (z ω-δ*t))) :
    (∫ ω,C ω ∂P)+(∫ ω,E ω ∂P) < ∫ ω,D ω ∂P := by
  have hDerivative (x y : ℝ) (hx : x∈Icc a b) (hy : y∈Icc a b) (hxy : x≤y) :
      (1+h)*(y-x)≤u y-u x := by
    have HM : MonotoneOn (fun z=>u z-(1+h)*z) (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · exact fun z hz=>((hSlope z hz).1.sub ((hasDerivAt_id z).const_mul (1+h))).continuousAt.continuousWithinAt
      · exact fun z hz=>((hSlope z (interior_subset hz)).1.sub
          ((hasDerivAt_id z).const_mul (1+h))).differentiableAt.differentiableWithinAt
      · intro z hz
        have H := (hSlope z (interior_subset hz)).1.sub ((hasDerivAt_id z).const_mul (1+h))
        have HH : HasDerivAt (fun z=>u z-(1+h)*z) (deriv u z-(1+h)) z := by
          change HasDerivAt (u - (fun y=> (1+h)*y)) (deriv u z-(1+h)) z
          simpa only [mul_one,id_eq] using H
        have he := HH.deriv
        rw [he]
        exact sub_nonneg.mpr (hSlope z (interior_subset hz)).2
    have h := HM hx hy hxy
    linarith
  let K := Real.exp (-q*t)*(1+h)*(δ*t)
  have hStep (ω : Ω) : G.indicator (fun _=>K) ω ≤ D ω-E ω := by
    by_cases hω : ω∈G
    · rw [indicator_of_mem hω,(hGood ω hω).2.2]
      have hL := hDerivative _ _ (hGood ω hω).1 (hGood ω hω).2.1 (by linarith [mul_pos hδ ht])
      rw [show z ω-(z ω-δ*t)=δ*t by ring] at hL
      dsimp only [K]
      nlinarith [mul_le_mul_of_nonneg_left hL (Real.exp_nonneg (-q*t))]
    · simpa only [indicator_of_notMem hω] using sub_nonneg.mpr (hMono ω)
  have hIntegr : Integrable (G.indicator (fun _ : Ω=>K)) P := by
    -- The real schedule uses a probability space; finiteness of the good event follows
    -- from the strictly positive real mass in hWin.
    have hfin : P G≠⊤ := by
      intro hhg
      have he : P.real G=0 := by simp [Measure.real,hhg]
      rw [he,zero_mul,zero_mul] at hWin
      linarith
    exact (integrable_indicator_iff hG).2 (integrableOn_const hfin)
  have hLow := integral_mono hIntegr (hDI.sub hEI) hStep
  change (∫ ω,G.indicator (fun _=>K) ω ∂P)≤(∫ ω,D ω-E ω ∂P) at hLow
  rw [integral_indicator hG,integral_const,integral_sub hDI hEI,smul_eq_mul] at hLow
  have hm : (P.restrict G).real univ=P.real G := by simp [Measure.real,hG]
  rw [hm] at hLow
  have hStrict := mul_lt_mul_of_pos_right hWin (mul_pos hδ ht)
  dsimp only [K] at hLow
  linarith only [hLow,hStrict,hCost]
