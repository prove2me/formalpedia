-- Prove2me | solution 1 for RefractedLevy2010.Bridges.fullDensityPointwiseStrongApprox
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:47:22.507862+00:00
-- url     : https://prove2.me/submissions/1be57f2e-d7bb-46c7-9147-9e81ddc066e6

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_a8.hex_a6.Thm_RefractedLevy2010_Bridges_strongApproxRootPairConvergence
import Theorems.hex_d9.hex_3f.Thm_RefractedLevy2010_Bridges_scalePairUOCConvergence
import Theorems.hex_e0.hex_d6.Thm_RefractedLevy2010_Bridges_scaleAbsolutelyContinuous
import Theorems.hex_4c.hex_82.Thm_RefractedLevy2010_Bridges_refractionHConvergence
import Theorems.hex_55.hex_56.Thm_RefractedLevy2010_Bridges_refractionWConvergence
import Theorems.hex_89.hex_b2.Thm_RefractedLevy2010_Bridges_movingTailLaplace
import Theorems.hex_d4.hex_ad.Thm_RefractedLevy2010_Bridges_shiftedDerivativeTailConvergence
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_7f.hex_6a.Thm_LoeffenRenaud2010_Bridges_weighted_laplace_tail_bound

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000

private theorem scaleMeasurable (W : ℝ → ℝ) (hW0 : ∀ s < 0, W s = 0)
    (hC : ContinuousOn W (Ici 0)) : Measurable W := by
  have hM := hC.measurable_piecewise continuousOn_const measurableSet_Ici
    (f := W) (g := fun _ : ℝ => (0 : ℝ))
  have hEq : (Ici (0 : ℝ)).piecewise W (fun _ => 0) = W := by
    funext x
    by_cases hx : 0 ≤ x
    · simp [hx]
    · simp [hx,hW0 x (lt_of_not_ge hx)]
  rwa [hEq] at hM

private theorem scaleGlobMon (W : ℝ → ℝ) (hW0 : ∀ s < 0, W s = 0)
    (hWn : ∀ s, 0 ≤ s → 0 ≤ W s) (hC : MonotoneOn W (Ici 0)) : Monotone W := by
  intro x y hxy
  by_cases hy : y < 0
  · rw [hW0 x (hxy.trans_lt hy),hW0 y hy]
  by_cases hx : x < 0
  · rw [hW0 x hx]; exact hWn y (le_of_not_gt hy)
  exact hC (mem_Ici.mpr (le_of_not_gt hx)) (mem_Ici.mpr (le_of_not_gt hy)) hxy

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ) (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ)
    (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (happrox : StrongApprox X Xn δ)
    (b x : ℝ) (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p)
    (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (Wn Vn : ℕ → ℝ → ℝ) (pn rn : ℕ → ℝ)
    (hWn : ∀ n, IsScaleFunction (Xn n) q (Wn n))
    (hVn : ∀ n, IsScale (fun θ => (Xn n).ψ θ - δ*θ) q (Vn n))
    (hpn : ∀ n, IsRoot (Xn n).ψ q (pn n))
    (hrn : ∀ n, IsRoot (fun θ => (Xn n).ψ θ - δ*θ) q (rn n)) :
    ∀ y : ℝ, Tendsto (fun n => fullDensity (Wn n) (Vn n) δ b (pn n) (rn n) x y)
      atTop (𝓝 (fullDensity W V δ b p r x y)) := by
  obtain ⟨hP,hR,hp0,hpr,s,hs,hsr,hqs,hqsn,hExp⟩ :=
    Bridges.strongApproxRootPairConvergence X δ hδ hUBV 𝓕n Xn happrox q hq p r hp hr pn rn hpn hrn
  obtain ⟨hWpt,hVpt,hUniform⟩ :=
    Bridges.scalePairUOCConvergence X δ hδ hUBV 𝓕n Xn happrox q hq W V hW hV Wn Vn hWn hVn
  have hWu (a c : ℝ) (ha : 0 ≤ a) (_ : a ≤ c) :
      TendstoUniformlyOn Wn W atTop (Icc a c) :=
    (hUniform _ (fun _ hx => ha.trans hx.1) isCompact_Icc).1
  have hVu (a c : ℝ) (ha : 0 ≤ a) (_ : a ≤ c) :
      TendstoUniformlyOn Vn V atTop (Icc a c) :=
    (hUniform _ (fun _ hx => ha.trans hx.1) isCompact_Icc).2
  have hXpos : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => hUBV H.1
  have hXnpos (n : ℕ) : ¬ ((Xn n).BoundedVariation ∧ (Xn n).drift ≤ 0) :=
    fun H => (((happrox.1 n).2.1.trans ((happrox.1 n).2.2 H.1))).not_ge H.2
  obtain ⟨Y,_,hσ,hν,hψ,_⟩ := Bridges.subtractDeterministicDrift X δ
  choose Yn hYn hsYn hνYn hψYn hdYn using
    (fun n => Bridges.subtractDeterministicDrift (Xn n) δ)
  have hYpos : ¬ (Y.BoundedVariation ∧ Y.drift ≤ 0) := fun H =>
    hUBV (by simpa only [SpectrallyNegativeLevy.BoundedVariation,hσ,hν] using H.1)
  have hYnpos (n : ℕ) : ¬ ((Yn n).BoundedVariation ∧ (Yn n).drift ≤ 0) := fun H => by
    have hD := (happrox.1 n).2.2 (happrox.1 n).1
    rw [hdYn n] at H
    exact (sub_pos.mpr hD).not_ge H.2
  have hShiftScale (Z : SpectrallyNegativeLevy P 𝓕) (W' : ℝ → ℝ)
      (h : IsScale Z.ψ q W') : IsScaleFunction Z q W' :=
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun θ hθ hqθ => by
      simpa only [neg_mul] using h.2.2.2.2 θ hθ hqθ⟩
  have hVY : IsScaleFunction Y q V :=
    hShiftScale Y V (by rw [funext hψ]; exact hV)
  have hVYn (n : ℕ) : IsScaleFunction (Yn n) q (Vn n) := by
    have h : IsScale (Yn n).ψ q (Vn n) := by rw [funext (hψYn n)]; exact hVn n
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
    intro θ hθ hs
    simpa only [neg_mul] using h.2.2.2.2 θ hθ hs
  have hHead : Tendsto (fun n => h (Vn n) δ b (pn n) x) atTop (𝓝 (h V δ b p x)) :=
    Bridges.refractionHConvergence V Vn p pn δ b x hP hV.1 (fun n => (hVn n).1)
      hV.2.2.1 (fun n => (hVn n).2.2.1) hVu
  have hCoeff : Tendsto
      (fun n => h (Vn n) δ b (pn n) x * Real.exp (-pn n*b) * ((rn n-pn n)/pn n))
      atTop (𝓝 (h V δ b p x * Real.exp (-p*b) * ((r-p)/p))) :=
    (hHead.mul ((hP.neg.mul_const b).rexp)).mul ((hR.sub hP).div hP hp0.ne')
  have hSI : IntegrableOn (fun x => Real.exp (-s*x)*W x) (Ioi 0) := by
    simpa only [neg_mul] using (hW.2.2.2.2 s hs hqs).1
  have hSIn : ∀ᶠ n in atTop, IntegrableOn (fun x => Real.exp (-s*x)*Wn n x) (Ioi 0) :=
    hqsn.mono fun n hn => by simpa only [neg_mul] using ((hWn n).2.2.2.2 s hs hn).1
  have hSL : Tendsto (fun n => ∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*Wn n x)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*W x)) := by
    simp_rw [neg_mul]
    rw [(hW.2.2.2.2 s hs hqs).2]
    simp_rw [← neg_mul]
    refine ((hExp.sub_const q).inv₀ (sub_ne_zero.mpr hqs.ne')).congr' ?_
    filter_upwards [hqsn] with n hn
    simpa only [neg_mul] using ((hWn n).2.2.2.2 s hs hn).2.symm
  let M := |∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*W x|+1
  have hM : 0 < M := by dsimp [M]; positivity
  have hM' : (∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*W x) < M := by
    dsimp [M]; linarith [le_abs_self (∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*W x)]
  have hMN := ((tendsto_order.mp hSL).2 M hM').mono fun n H => H.le
  have hr0 := hp0.trans hpr
  have hRnr := (tendsto_order.mp hR).1 s hsr
  intro y
  have hK : Tendsto (fun n => kernel (Wn n) (Vn n) δ b x y) atTop
      (𝓝 (kernel W V δ b x y)) := by
    by_cases hby : b ≤ y
    · simpa only [kernel,if_pos hby] using hVpt (x-y)
    · simp only [kernel,if_neg hby]
      exact Bridges.refractionWConvergence W V Wn Vn δ b x y (le_of_not_ge hby)
        hV.1 (fun n => (hVn n).1) hWpt
        (fun n => scaleGlobMon _ (hWn n).1 (hWn n).2.1 (hWn n).2.2.2.1)
        (Bridges.scaleAbsolutelyContinuous X hXpos q hq.le W hW)
        (fun n => Bridges.scaleAbsolutelyContinuous (Xn n) (hXnpos n) q hq.le (Wn n) (hWn n))
        (Bridges.scaleAbsolutelyContinuous Y hYpos q hq.le V hVY)
        (fun n => Bridges.scaleAbsolutelyContinuous (Yn n) (hYnpos n) q hq.le (Vn n) (hVYn n))
        hWu hVu
  have hC : Tendsto (fun n => if b ≤ y then Real.exp (-rn n*(y-b))/δ else
        Real.exp (rn n*b)*tailLaplace (fun z => deriv (Wn n) (z-y)) (rn n) b)
      atTop (𝓝 (if b ≤ y then Real.exp (-r*(y-b))/δ else
        Real.exp (r*b)*tailLaplace (fun z => deriv W (z-y)) r b)) := by
    by_cases hby : b ≤ y
    · simpa only [if_pos hby] using ((hR.neg.mul_const (y-b)).rexp).div_const δ
    · have hby' := (lt_of_not_ge hby).le
      have hm := sub_nonneg.mpr hby'
      have hTailW := Bridges.movingTailLaplace W Wn r rn s (b-y) hs hm hsr hR
        (scaleMeasurable W hW.1 hW.2.2.1) hW.2.2.1
        (fun n => scaleMeasurable (Wn n) (hWn n).1 (hWn n).2.2.1)
        (fun x hx => hW.2.1 x hx.le) (fun n x hx => (hWn n).2.1 x hx.le)
        hSI hSIn M hM hM'.le hMN (fun K hK => hWu 0 K le_rfl hK)
      have hi := (LoeffenRenaud2010.Bridges.weighted_laplace_tail_bound W s r (b-y)
        hsr.le hm (fun x hx => hW.2.1 x hx.le) hSI).1
      have hin : ∀ᶠ n in atTop, IntegrableOn (fun t => Real.exp (-rn n*t)*Wn n t) (Ioi (b-y)) := by
        filter_upwards [hSIn,hRnr] with n hI hn
        exact (LoeffenRenaud2010.Bridges.weighted_laplace_tail_bound (Wn n) s (rn n) (b-y)
          hn.le hm (fun x hx => (hWn n).2.1 x hx.le) hI).1
      have hTailD := Bridges.shiftedDerivativeTailConvergence X 𝓕n Xn hXpos hXnpos q hq.le
        W Wn hW hWn r b y rn hr0 hby' hR hi hin hTailW (hWpt (b-y))
      simpa only [if_neg hby] using (hR.mul_const b).rexp.mul hTailD
  simpa only [fullDensity,mul_assoc,div_eq_mul_inv] using (hCoeff.mul hC).sub hK
