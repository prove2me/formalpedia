-- Prove2me | Theorems.hex_17.hex_72.Thm_LoeffenRenaud2010_Bridges_actual_large_jump_forces_discounted_deficit
-- name    : LoeffenRenaud2010.Bridges.actual_large_jump_forces_discounted_deficit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:30:15.255033+00:00
-- url     : https://prove2.me/theorems/1772070e-8027-5ce2-a2f3-95e995bdfce5
-- title:
--   A sufficiently large downward jump forces a discounted affine deficit
-- statement:
--   The predictable left reserve bounds the pre-jump exposure, and the negative jump pins the strict ruin clock exactly.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_large_jump_forces_discounted_deficit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x q S K M : ℝ) (hq : 0 ≤ q) (hK : 0 < K) (hM : 0 ≤ M)
    (D : ℝ≥0 → Ω → ℝ) (hD : LoeffenRenaud2010.admissible X x D)
    (w : Ω) (T t : ℝ≥0) (ht : 0 < t) (htT : t ≤ T)
    (htR : (t : ℝ≥0∞) ≤ ruinTime X x D w)
    (hcap : x + Function.leftLim (fun u => X.X u w) t - D t w ≤ M)
    (hjump : X.X t w - Function.leftLim (fun u => X.X u w) t ≤
      -(2*(M+max (S/K) 0)+1)) :
    (t : ℝ≥0∞) = ruinTime X x D w ∧
      Real.exp (-q*(T : ℝ)) * (K/2) * (Function.leftLim (fun u => X.X u w) t-X.X t w) ≤
        -LoeffenRenaud2010.discountedTerminal X q x S K D w := by
  sorry
