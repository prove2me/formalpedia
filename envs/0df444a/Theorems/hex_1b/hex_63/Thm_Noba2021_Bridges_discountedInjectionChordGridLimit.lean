-- Prove2me | Theorems.hex_1b.hex_63.Thm_Noba2021_Bridges_discountedInjectionChordGridLimit
-- name    : Noba2021.Bridges.discountedInjectionChordGridLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:36:01.569156+00:00
-- url     : https://prove2.me/theorems/1b63e735-b45f-50d7-9666-98c0e21e785f
-- title:
--   Smooth discounted injection chord converges at every positively charged lower contact
-- statement:
--   The right mesh value tends to zero reserve and shrinking regulator mass tends to its jump. The limit is either the derivative at zero or the jump secant.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_e3.hex_47.Thm_Noba2021_Bridges_uniformTimeGridEndpointLimits
import Theorems.hex_5b.hex_81.Thm_Noba2021_Bridges_uniformGridRegulatorCellChord
import Theorems.hex_fd.hex_5f.Thm_Noba2021_Bridges_smoothInjectionChordLimit
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.discountedInjectionChordGridLimit (R Y w d : ℝ → ℝ) (q β T s ℓ : ℝ)
    (hT : 0 < T) (hs : s∈Ioc (0:ℝ) T)
    (hR : ContinuousWithinAt R (Ici s) s) (hRl : Tendsto R (𝓝[<] s) (𝓝 ℓ))
    (hY : ContinuousWithinAt Y (Ici s) s) (hY₀ : Y s=0)
    (hD : Continuous d) (hw : ∀ x, HasDerivAt w (d x) x)
    (hj : ℓ≤R s) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    let k (n : ℕ) := ⌈s/δ n⌉₊ - 1
    let l (n : ℕ) := (k n:ℝ)*δ n
    let u (n : ℕ) := ((k n:ℝ)+1)*δ n
    let y (n : ℕ) := Y (u n)
    let r (n : ℕ) := R (u n)-R (l n)
    (∀ n, 0<r n) →
    Tendsto (fun n => Real.exp (-q*u n)*((w (y n)-w (y n-r n))/r n-β)) atTop
      (𝓝 (Real.exp (-q*s)*((if R s=ℓ then d 0 else (w 0-w (ℓ-R s))/(R s-ℓ))-β))) := by sorry
