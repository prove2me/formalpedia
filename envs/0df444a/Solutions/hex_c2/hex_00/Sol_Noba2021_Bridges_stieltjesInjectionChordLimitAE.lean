-- Prove2me | solution 1 for Noba2021.Bridges.stieltjesInjectionChordLimitAE
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:19:44.989072+00:00
-- url     : https://prove2.me/submissions/b79952b3-d014-4997-87f5-be38a6829375

import Theorems.hex_1b.hex_63.Thm_Noba2021_Bridges_discountedInjectionChordGridLimit
import Theorems.hex_1a.hex_b8.Thm_Noba2021_Bridges_uniformGridCellMassPositiveAE
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (R : StieltjesFunction ℝ) (Y w d : ℝ → ℝ) (q β T : ℝ)
    (hT : 0<T)
    (hD : Continuous d) (hw : ∀ x, HasDerivAt w (d x) x)
    (hC : ∀ᵐ s ∂(R.measure),Y s=0)
    (hY : ∀ s, ContinuousWithinAt Y (Ici s) s) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    let k (n : ℕ) (s : ℝ) := ⌈s/δ n⌉₊ - 1
    let l (n : ℕ) (s : ℝ) := (k n s:ℝ)*δ n
    let u (n : ℕ) (s : ℝ) := ((k n s:ℝ)+1)*δ n
    let y (n : ℕ) (s : ℝ) := Y (u n s)
    let r (n : ℕ) (s : ℝ) := R (u n s)-R (l n s)
    let j (s : ℝ) := R s-Function.leftLim R s
    ∀ᵐ s ∂(R.measure).restrict (Ioc 0 T),
      Tendsto (fun n => Real.exp (-q*u n s)*((w (y n s)-w (y n s-r n s))/r n s-β)) atTop
        (𝓝 (Real.exp (-q*s)*((if j s=0 then d 0 else (w 0-w (-j s))/(j s))-β))) := by
  dsimp only
  filter_upwards [ae_mono Measure.restrict_le_self hC,
    ae_restrict_mem (μ:=R.measure) measurableSet_Ioc,
    Noba2021.Bridges.uniformGridCellMassPositiveAE R.measure T hT] with s hYs hs hMass
  let ℓ := Function.leftLim R s
  have hj : ℓ ≤ R s := R.mono.leftLim_le le_rfl
  have H := Noba2021.Bridges.discountedInjectionChordGridLimit R Y w d q β T s ℓ hT hs
    (R.right_continuous s) (R.mono.tendsto_leftLim s) (hY s) hYs hD hw hj
  dsimp only at H
  have hL (n : ℕ) : 0<
      R ((((⌈s/(T/((n:ℝ)+1))⌉₊ - 1 : ℕ):ℝ)+1)*(T/((n:ℝ)+1)))-
      R (((⌈s/(T/((n:ℝ)+1))⌉₊ - 1 : ℕ):ℝ)*(T/((n:ℝ)+1))) := by
    have H := hMass n
    rw [R.measure_Ioc] at H
    exact ENNReal.ofReal_pos.mp H
  simpa only [ℓ,sub_eq_zero,neg_sub] using H hL
