-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.nk_vi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:19:02.517237+00:00
-- url     : https://prove2.me/submissions/d17f3e89-1a42-4c7d-8b96-d8691b539e0c

import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
import Definitions.hex_dc.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NkExponent
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (c Ah ρ u τ : ℝ) (hc : 0 < c) (hA : 0 < Ah) (hρ0 : 0 ≤ ρ) (hρc : ρ ≤ c) (hρA : ρ ≤ Ah) (hu0 : 0 ≤ u)
    (hτ0 : 0 < τ) (hτ : τ < 1 / 4) (hu : 2 * τ * max c Ah < u) : ρ * (c + Ah - u - ρ) ≤ (1 - τ) * (c * Ah) := by
  have hid : ρ * (c + Ah - u - ρ) = c * Ah - (c - ρ) * (Ah - ρ) - ρ * u := by ring
  rw [hid]
  have h1 : 0 ≤ (c - ρ) * (Ah - ρ) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ ρ * u := mul_nonneg hρ0 hu0
  have hcA : 0 < c * Ah := mul_pos hc hA
  rcases le_total c Ah with h | h
  · rw [max_eq_right h] at hu
    rcases le_total (c / 2) ρ with h3 | h3
    · have : c / 2 * (2 * τ * Ah) ≤ ρ * u := mul_le_mul h3 hu.le (by positivity) hρ0
      nlinarith
    · have : c / 2 * (Ah / 2) ≤ (c - ρ) * (Ah - ρ) := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      nlinarith
  · rw [max_eq_left h] at hu
    rcases le_total (Ah / 2) ρ with h3 | h3
    · have : Ah / 2 * (2 * τ * c) ≤ ρ * u := mul_le_mul h3 hu.le (by positivity) hρ0
      nlinarith
    · have : c / 2 * (Ah / 2) ≤ (c - ρ) * (Ah - ρ) := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      nlinarith
end Formalism.MainNotions.ColumnSystems.Pf
