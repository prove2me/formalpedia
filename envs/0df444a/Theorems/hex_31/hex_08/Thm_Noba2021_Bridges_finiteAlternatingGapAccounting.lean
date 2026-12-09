-- Prove2me | Theorems.hex_31.hex_08.Thm_Noba2021_Bridges_finiteAlternatingGapAccounting
-- name    : Noba2021.Bridges.finiteAlternatingGapAccounting
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:27:40.30789+00:00
-- url     : https://prove2.me/theorems/3108443d-2f01-5001-a9b2-ba2c216db1c2
-- title:
--   Exact finite saturated alternating cash gaps
-- statement:
--   When the two active overruns in each completed two-sided reflection cycle exceed the band increment, saturation makes each difference of cumulative regulators grow by exactly that increment.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_17.hex_97.Thm_Noba2021_Bridges_clippedGapSaturation
import Mathlib
open Set
set_option autoImplicit false

theorem Noba2021.Bridges.finiteAlternatingGapAccounting (ε : ℝ) (hε : 0 ≤ ε) (u d : ℕ → ℝ)
    (hu : ∀ i, ε ≤ u i) (hd : ∀ i, ε ≤ d i)
    (g L R : ℕ → ℝ) (hg₀ : g 0 = 0) (hL₀ : L 0 = 0) (hR₀ : R 0 = 0)
    (hstep : ∀ i,
      let a := max 0 (u i)-max 0 (u i-(ε-g i))
      let b := max 0 (d i)-max 0 (d i-(g i+a))
      g (i+1) = g i+a-b ∧ L (i+1) = L i+a ∧ R (i+1) = R i+b) :
    ∀ i, g i = 0 ∧ L i = i*ε ∧ R i = i*ε := by sorry
