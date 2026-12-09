-- Prove2me | solution 1 for Noba2021.Bridges.discountedOccupiedHorizonLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:10:27.222999+00:00
-- url     : https://prove2.me/submissions/d12cbad1-6d80-4bad-90fd-bf7b7d3372df

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω×ℝ → ℝ) (hY : Measurable Y)
    (g : ℝ → ℝ) (hg : Measurable g) (q C : ℝ) (hq : 0<q) (hC : 0≤C)
    (hB : ∀ᵐ ω ∂P, ∀ t≥0, |g (Y (ω,t))|≤C) :
    Tendsto (fun n : ℕ => ∫ ω, ∫ s in Ioc (0:ℝ) (n:ℝ),
        Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P) atTop
      (𝓝 (∫ ω, ∫ s in Ici (0:ℝ),Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P)) := by
  let m := (volume : Measure ℝ).restrict (Ici (0:ℝ))
  let h (ω : Ω) (s : ℝ) := Real.exp (-q*s)*g (Y (ω,s))
  let gₙ (n : ℕ) (ω : Ω) (s : ℝ) := (Ioc (0:ℝ) (n:ℝ)).indicator (h ω) s
  let d (s : ℝ) := C*Real.exp (-q*s)
  have hd : Integrable d m :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0)).const_mul C
  have hM : Measurable (fun p : Ω×ℝ => h p.1 p.2) :=
    (by fun_prop : Measurable (fun p : Ω×ℝ => Real.exp (-q*p.2))).mul (hg.comp hY)
  have hN (n : ℕ) : Measurable (fun p : Ω×ℝ => gₙ n p.1 p.2) := by
    let S : Set (Ω×ℝ) := Prod.snd ⁻¹' Ioc (0:ℝ) (n:ℝ)
    exact hM.indicator (measurable_snd measurableSet_Ioc)
  have hL : ∀ᵐ s ∂m, 0<s := by
    have H := ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ici (a:=(0:ℝ)))
    have H₀ : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (0:ℝ) :=
      ae_iff.mpr (by simp)
    filter_upwards [H,ae_mono (Measure.restrict_le_self (s:=Ici (0:ℝ))) H₀] with s h he
    exact lt_of_le_of_ne h he.symm
  have H (ω : Ω) (ho : ∀ t≥0, |g (Y (ω,t))|≤C) (n : ℕ) :
      ∀ᵐ t ∂m, ‖gₙ n ω t‖≤d t := by
    filter_upwards [hL] with t ht
    by_cases h : t∈Ioc (0:ℝ) (n:ℝ)
    · dsimp only [gₙ]
      rw [indicator_of_mem h,Real.norm_eq_abs]
      change |Real.exp (-q*t)*g (Y (ω,t))|≤C*Real.exp (-q*t)
      rw [abs_mul,abs_of_nonneg (Real.exp_pos _).le,mul_comm C]
      exact mul_le_mul_of_nonneg_left (ho t ht.le) (Real.exp_pos _).le
    · simpa only [gₙ,indicator_of_notMem h,norm_zero,d] using mul_nonneg hC (Real.exp_pos (-q*t)).le
  have hT : ∀ᵐ ω ∂P,Tendsto (fun n => ∫ s,gₙ n ω s ∂m) atTop (𝓝 (∫ s,h ω s ∂m)) := by
    filter_upwards [hB] with ω ho
    apply tendsto_integral_of_dominated_convergence d (fun n =>
      ((hN n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      hd (H ω ho)
    filter_upwards [hL] with s hs
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩ := exists_nat_ge s
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (indicator_of_mem (show s∈Ioc (0:ℝ) (n:ℝ) from ⟨hs,hN.trans (by exact_mod_cast hn)⟩) _).symm
  have hTB (n : ℕ) : ∀ᵐ ω ∂P, ‖∫ s,gₙ n ω s ∂m‖≤∫ s,d s ∂m :=
    hB.mono (fun ω ho => norm_integral_le_of_norm_le hd (H ω ho n))
  have HH := tendsto_integral_of_dominated_convergence (fun _ : Ω => ∫ s,d s ∂m)
    (fun n => ((hN n).stronglyMeasurable.integral_prod_right' (ν:=m)).aestronglyMeasurable)
    (integrable_const _) hTB hT
  have hEq (n : ℕ) (ω : Ω) : (∫ s,gₙ n ω s ∂m)=
      ∫ s in Ioc (0:ℝ) (n:ℝ),h ω s ∂(volume : Measure ℝ) := by
    dsimp only [gₙ,m]
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc (0:ℝ) (n:ℝ) ⊆ Ici 0 from fun _ h => h.1.le)]
  simpa only [hEq,h,m] using HH
