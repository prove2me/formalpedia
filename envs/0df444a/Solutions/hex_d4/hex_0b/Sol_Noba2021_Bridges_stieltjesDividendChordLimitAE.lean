-- Prove2me | solution 1 for Noba2021.Bridges.stieltjesDividendChordLimitAE
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:42:15.204642+00:00
-- url     : https://prove2.me/submissions/117fdfc6-ad09-4a8c-97a1-9d18a276ef13

import Theorems.hex_75.hex_a8.Thm_Noba2021_Bridges_discountedAffineDividendChordVanishes
import Theorems.hex_1a.hex_b8.Thm_Noba2021_Bridges_uniformGridCellMassPositiveAE
import Theorems.hex_5b.hex_81.Thm_Noba2021_Bridges_uniformGridRegulatorCellChord
import Theorems.hex_e3.hex_47.Thm_Noba2021_Bridges_uniformTimeGridEndpointLimits
import Theorems.hex_85.hex_dd.Thm_Noba2021_Bridges_stieltjesSingularOtherJumpZeroAE
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (A B : StieltjesFunction ℝ) (Y w : ℝ → ℝ) (a b q T : ℝ)
    (hT : 0<T) (hab : a<b)
    (hAff : ∀ z ≥ a,w z=w a+(z-a))
    (hSing : A.measure ⟂ₘ B.measure)
    (hC : ∀ᵐ s ∂A.measure, Y s=b)
    (hY : ∀ s, ContinuousWithinAt Y (Ici s) s) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    let k (n : ℕ) (s : ℝ) := ⌈s/δ n⌉₊ - 1
    let l (n : ℕ) (s : ℝ) := (k n s:ℝ)*δ n
    let u (n : ℕ) (s : ℝ) := ((k n s:ℝ)+1)*δ n
    let y (n : ℕ) (s : ℝ) := Y (u n s)
    let p (n : ℕ) (s : ℝ) := A (u n s)-A (l n s)
    let r (n : ℕ) (s : ℝ) := B (u n s)-B (l n s)
    ∀ᵐ s ∂A.measure.restrict (Ioc 0 T),
      Tendsto (fun n => Real.exp (-q*u n s)*
        (1-(w (y n s+p n s-r n s)-w (y n s-r n s))/p n s)) atTop (𝓝 0) := by
  dsimp only
  have hOther := Noba2021.Bridges.stieltjesSingularOtherJumpZeroAE A B hSing
  filter_upwards [ae_mono Measure.restrict_le_self hC,ae_mono Measure.restrict_le_self hOther,
    ae_restrict_mem (μ:=A.measure) measurableSet_Ioc,
    Noba2021.Bridges.uniformGridCellMassPositiveAE A.measure T hT] with s hYs hJ hs hMass
  let δ (n : ℕ) := T/((n:ℝ)+1)
  let k (n : ℕ) := ⌈s/δ n⌉₊ - 1
  let l (n : ℕ) := (k n:ℝ)*δ n
  let u (n : ℕ) := ((k n:ℝ)+1)*δ n
  let y (n : ℕ) := Y (u n)
  let p (n : ℕ) := A (u n)-A (l n)
  let r (n : ℕ) := B (u n)-B (l n)
  have he := (Noba2021.Bridges.uniformTimeGridEndpointLimits T s hT hs).2
  have hY' : Tendsto y atTop (𝓝 b) := by
    simpa only [y,hYs,Function.comp_def] using (hY s).tendsto.comp he
  have hPL (n : ℕ) : 0<p n := by
    have H := hMass n
    change 0<A.measure (Ioc (l n) (u n)) at H
    rw [A.measure_Ioc] at H
    exact ENNReal.ofReal_pos.mp H
  have hR : Tendsto r atTop (𝓝 0) := by
    have HL := B.mono.tendsto_leftLim s
    have H := Noba2021.Bridges.uniformGridRegulatorCellChord (B : ℝ → ℝ) T s (Function.leftLim B s)
      hT hs (B.right_continuous s) HL
    change Tendsto r atTop (𝓝 (B s-Function.leftLim B s)) at H
    rwa [hJ] at H
  exact Noba2021.Bridges.discountedAffineDividendChordVanishes w a b hab hAff y p r
    (fun n => Real.exp (-q*u n)) hPL hY' hR
