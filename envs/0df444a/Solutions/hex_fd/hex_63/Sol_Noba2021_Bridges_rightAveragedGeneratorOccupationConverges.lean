-- Prove2me | solution 1 for Noba2021.Bridges.rightAveragedGeneratorOccupationConverges
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:37:26.936666+00:00
-- url     : https://prove2.me/submissions/7a567f48-242a-4c1c-88a3-6baa07c54c23

import Theorems.hex_93.hex_a1.Thm_Noba2021_Bridges_rightContinuousTriplePositiveAverage
import Theorems.hex_84.hex_35.Thm_Noba2021_Bridges_triplePositiveAverageLocalBound
import Theorems.hex_04.hex_81.Thm_Noba2021_Bridges_rightAverageLocallyBoundedMeasurable
import Theorems.hex_f8.hex_2a.Thm_Noba2021_Bridges_expectedCompactOccupationConvergence
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω×ℝ → ℝ) (hY : Measurable Y)
    (q B T : ℝ) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hBY : ∀ᵐ ω ∂P, ∀ t∈Ioc (0:ℝ) T,Y (ω,t)∈Icc 0 B)
    (g : ℝ → ℝ) (hg : Measurable g)
    (hR : ∀ x≥0, ContinuousWithinAt g (Ici x) x)
    (hBound : ∀ B≥0, ∃ C≥0, ∀ x∈Icc (0:ℝ) B, |g x| ≤ C) :
    let ε (n : ℕ) := 1/((n:ℝ)+1)
    let A (n : ℕ) (f : ℝ → ℝ) (x : ℝ) := (∫ s in ε n..2*ε n,f (x+s))/ε n
    let G (n : ℕ) := A n (A n (A n g))
    Tendsto (fun n => ∫ ω, ∫ s in Ioc (0:ℝ) T, Real.exp (-q*s)*G n (Y (ω,s)) ∂volume ∂P)
      atTop (𝓝 (∫ ω, ∫ s in Ioc (0:ℝ) T, Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P)) := by
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  let A (e : ℝ) (f : ℝ → ℝ) (x : ℝ) := (∫ s in e..2*e,f (x+s))/e
  let G (e : ℝ) := A e (A e (A e g))
  have hε (n : ℕ) : 0<ε n := by unfold ε; positivity
  have hε₁ (n : ℕ) : ε n≤1 := by unfold ε; exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by positivity)
  have hεT : Tendsto ε atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      Eventually.of_forall hε⟩
  have H (e : ℝ) (he : 0<e) := Noba2021.Bridges.rightAverageLocallyBoundedMeasurable g hg e he hBound
  have H₂ (e : ℝ) (he : 0<e) := Noba2021.Bridges.rightAverageLocallyBoundedMeasurable _
    (H e he).1 e he (H e he).2.2
  have H₃ (e : ℝ) (he : 0<e) := Noba2021.Bridges.rightAverageLocallyBoundedMeasurable _
    (H₂ e he).1 e he (H₂ e he).2.2
  obtain ⟨C,hC,hCB⟩ := hBound (B+6) (by linarith)
  have hG (n : ℕ) (x : ℝ) (hx : x∈Icc 0 B) : |G (ε n) x| ≤ C := by
    have H' := Noba2021.Bridges.triplePositiveAverageLocalBound g x (ε n) 0 C (hε n) hC
      (fun z hz => by
        simpa only [sub_zero] using hCB z ⟨hx.1.trans hz.1,by linarith [hz.2,hx.2,hε₁ n]⟩)
      (fun y hy => (H _ (hε n)).2.1 y (hx.1.trans hy.1))
      (fun y hy => (H₂ _ (hε n)).2.1 y (hx.1.trans hy.1))
      ((H₃ _ (hε n)).2.1 x hx.1)
    simpa only [G,A,sub_zero] using H'
  have hGT (x : ℝ) (hx : 0 ≤ x) : Tendsto (fun n => G (ε n) x) atTop (𝓝 (g x)) := by
    have H' := Noba2021.Bridges.rightContinuousTriplePositiveAverage g x (hR x hx)
      (fun e he => ⟨fun y hy => (H e he).2.1 y (hx.trans hy.1),
        fun y hy => (H₂ e he).2.1 y (hx.trans hy.1),(H₃ e he).2.1 x hx⟩)
    exact H'.comp hεT
  let f (n : ℕ) (ω : Ω) (t : ℝ) := Real.exp (-q*t)*G (ε n) (Y (ω,t))
  let J (ω : Ω) (t : ℝ) := Real.exp (-q*t)*g (Y (ω,t))
  have hf (n : ℕ) : Measurable (fun p : Ω×ℝ => f n p.1 p.2) :=
    (by fun_prop : Measurable (fun p : Ω×ℝ => Real.exp (-q*p.2))).mul ((H₃ _ (hε n)).1.comp hY)
  refine Noba2021.Bridges.expectedCompactOccupationConvergence P T C hC f J ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (fun ω n =>
      ((hf n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  · filter_upwards [hBY] with ω ho
    intro n
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with t ht
    have he : Real.exp (-q*t)≤1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ht.1.le)
    rw [Real.norm_eq_abs,show f n ω t=Real.exp (-q*t)*G (ε n) (Y (ω,t)) by rfl,
      abs_mul,abs_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (hG n _ (ho _ ht))
  · filter_upwards [hBY] with ω ho
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with t ht
    exact (hGT _ (ho _ ht).1).const_mul _
  · intro n
    exact ((hf n).stronglyMeasurable.integral_prod_right' (ν:=(volume : Measure ℝ).restrict (Ioc 0 T))).aestronglyMeasurable
