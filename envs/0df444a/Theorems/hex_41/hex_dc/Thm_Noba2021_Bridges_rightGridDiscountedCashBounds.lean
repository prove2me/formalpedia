-- Prove2me | Theorems.hex_41.hex_dc.Thm_Noba2021_Bridges_rightGridDiscountedCashBounds
-- name    : Noba2021.Bridges.rightGridDiscountedCashBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:27:31.758211+00:00
-- url     : https://prove2.me/theorems/41dc583c-8404-5c29-af43-4a764ff7148b
-- title:
--   Right-grid discounted cash brackets exact Stieltjes cash
-- statement:
--   Track the initial atom and each grid interval with a multiplicative expiration error controlled by the mesh.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_3a.hex_40.Thm_Noba2021_Bridges_initialRegulatorAtom
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.rightGridDiscountedCashBounds (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t) (q δ : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ht0 : t 0 = 0)
    (hmesh : ∀ n, (t (n+1):ℝ) ≤ (t n:ℝ)+δ) (N : ℕ) :
    let V := ∫⁻ s in Icc (0:ℝ) (t N:ℝ), ENNReal.ofReal (Real.exp (-q*s)) ∂(pathMeasure A)
    let G := ENNReal.ofReal (A 0) +
      ∑ n ∈ Finset.range N, ENNReal.ofReal (Real.exp (-q*(t (n+1):ℝ))) *
        ENNReal.ofReal (A (t (n+1))-A (t n))
    ENNReal.ofReal (Real.exp (-q*δ))*V ≤ G ∧ G ≤ V := by sorry
