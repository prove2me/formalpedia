-- Prove2me | solution 1 for Noba2021.Bridges.expectedSmoothedLowerCorrectionVanishes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:43:29.578273+00:00
-- url     : https://prove2.me/submissions/d7207711-e7c4-4653-8d27-9acb3589fba6

import Theorems.hex_52.hex_11.Thm_Noba2021_Bridges_smoothedLowerCashCorrectionVanishes
import Theorems.hex_0d.hex_15.Thm_Noba2021_Bridges_regulatorCellIntegralConverges
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Ω → Measure ℝ) (T q β : ℝ) (hq : 0 ≤ q) (hβ : 0≤β)
    (A : Ω → ℝ) (hA : Integrable A P)
    (hν : ∀ᵐ ω ∂P, ν ω (Ioc 0 T)<⊤ ∧ (ν ω (Ioc 0 T)).toReal ≤ A ω)
    (j : Ω → ℝ → ℝ) (hj : ∀ᵐ ω ∂P, ∀ᵐ s ∂(ν ω).restrict (Ioc 0 T), 0 ≤ j ω s)
    (w : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (hAff : ∀ x ≤ 0,w x=w 0+β*x)
    (hG : ∀ x, Tendsto (fun ε => G ε x) (𝓝[>] (0:ℝ)) (𝓝 (w x)))
    (hSlope : ∀ᵐ ω ∂P, ∀ᵐ s ∂(ν ω).restrict (Ioc 0 T), j ω s=0 →
        Tendsto (fun ε => deriv (G ε) 0) (𝓝[>] (0:ℝ)) (𝓝 β))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝[>] 0))
    (hLip : ∀ n, LipschitzWith ⟨β,hβ⟩ (G (ε n)))
    (hF : ∀ᵐ ω ∂P, Measurable (j ω)) :
    let C (n : ℕ) (ω : Ω) (s : ℝ) :=
      let k := j ω s
      Real.exp (-q*s)*((if k=0 then deriv (G (ε n)) 0 else (G (ε n) 0-G (ε n) (-k))/k)-β)
    (∀ n, AEStronglyMeasurable (fun ω => ∫ s in Ioc (0:ℝ) T,C n ω s ∂ν ω) P) →
    Tendsto (fun n => ∫ ω, ∫ s in Ioc (0:ℝ) T,C n ω s ∂ν ω ∂P) atTop (𝓝 0) := by
  dsimp only
  intro hm
  let C (n : ℕ) (ω : Ω) (s : ℝ) :=
    let k := j ω s
    Real.exp (-q*s)*((if k=0 then deriv (G (ε n)) 0 else (G (ε n) 0-G (ε n) (-k))/k)-β)
  have he (ω : Ω) (hm : Measurable (j ω)) (n : ℕ) : Measurable (C n ω) := by
    refine (by fun_prop : Measurable (fun s : ℝ => Real.exp (-q*s))).mul ?_
    exact (Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const
      ((measurable_const.sub ((hLip n).continuous.measurable.comp hm.neg)).div hm)).sub measurable_const
  have hb (n : ℕ) (ω : Ω) (s : ℝ) (hs : 0 ≤ s) (hj : 0 ≤ j ω s) : ‖C n ω s‖≤2*β := by
    let k := j ω s
    have H₀ : ‖deriv (G (ε n)) 0‖≤β := norm_deriv_le_of_lipschitz (hLip n)
    have H₁ (hk : k≠0) : |(G (ε n) 0-G (ε n) (-k))/k|≤β := by
      have hh := (hLip n).norm_sub_le (0:ℝ) (-k)
      rw [Real.norm_eq_abs,zero_sub,neg_neg,Real.norm_eq_abs,abs_of_nonneg hj] at hh
      rw [abs_div,abs_of_pos (lt_of_le_of_ne hj (Ne.symm hk))]
      exact (div_le_iff₀ (lt_of_le_of_ne hj (Ne.symm hk))).mpr hh
    have hv : |if k=0 then deriv (G (ε n)) 0 else (G (ε n) 0-G (ε n) (-k))/k|≤β := by
      split_ifs with h
      · simpa only [Real.norm_eq_abs] using H₀
      · exact H₁ h
    have hE : Real.exp (-q*s)≤1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hs)
    unfold C
    dsimp only
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_pos _).le]
    apply (mul_le_of_le_one_left (abs_nonneg _) hE).trans
    exact (abs_sub_le _ 0 _).trans (by simpa only [sub_zero,zero_sub,abs_neg,abs_of_nonneg hβ,two_mul] using add_le_add hv (le_refl β))
  have hLim : ∀ᵐ ω ∂P, ∀ᵐ s ∂(ν ω).restrict (Ioc 0 T),
      Tendsto (fun n => C n ω s) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hj,hSlope] with ω ho hS
    filter_upwards [ho,hS] with s hJ hD
    have H := (Noba2021.Bridges.smoothedLowerCashCorrectionVanishes w G β (j ω s) hJ hAff hG hD).comp hε
    simpa only [C,Function.comp_def,mul_zero] using H.const_mul (Real.exp (-q*s))
  have hBB : ∀ᵐ ω ∂P, ∀ n, ∀ᵐ s ∂(ν ω).restrict (Ioc 0 T), ‖C n ω s‖≤2*β := by
    filter_upwards [hj] with ω ho
    intro n
    filter_upwards [ho,ae_restrict_mem (μ:=ν ω) measurableSet_Ioc] with s hJ hs
    exact hb n ω s hs.1.le hJ
  have H := Noba2021.Bridges.regulatorCellIntegralConverges P ν T (2*β) (by positivity) A hA hν
    C (fun _ _ => 0) (hF.mono (fun ω ho => ⟨fun n => (he ω ho n).aestronglyMeasurable,
      measurable_const.aestronglyMeasurable⟩)) hBB hLim hm
  simpa only [integral_zero] using H
