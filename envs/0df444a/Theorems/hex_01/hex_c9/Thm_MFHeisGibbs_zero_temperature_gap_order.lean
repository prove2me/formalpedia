-- Prove2me | Theorems.hex_01.hex_c9.Thm_MFHeisGibbs_zero_temperature_gap_order
-- name    : MFHeisGibbs.zero_temperature_gap_order
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T07:17:01.539141+00:00
-- url     : https://prove2.me/theorems/01c9227f-f79b-5aa9-9f04-01871c3d5bcf
-- title:
--   Zero-temperature gap phase for the coherent, Davies and Gaussian samplers
-- statement:
--   At zero temperature, each of the three mean-field Heisenberg samplers has a scalar fixed-observable space and spectral gap of order 1/n for all n ≥ 2. The coherent and Davies jump amplitudes satisfy 0 < c₀ ≤ c₋ ≤ 1. For the Gaussian sampler the filter has value c₀ at zero and limit c₋ at negative infinity, and its width is positive.
-- source:
--   Raikovich, Mák, Czabán and Gilyén, https://arxiv.org/abs/2610.06818, Theorem 1 (zero-temperature clause), from Theorem 3.

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_c9.hex_83.Def_MFHeisGibbs_Mixing
import Definitions.hex_d8.hex_4e.Def_MFHeisGibbs_Gap
open Filter Topology

namespace MFHeisGibbs

theorem zero_temperature_gap_order : ∀ (f : ℝ → ℂ) (c₀ cm : ℝ), IsKMSFilter f → f 0 = c₀ → Tendsto f atBot (𝓝 (cm : ℂ)) →
    0 < c₀ → c₀ ≤ cm → cm ≤ 1 → ∀ s : ℝ, 0 < s →
    GapOrder (LCinf c₀ cm) 1 ∧ GapOrder (LDinf c₀ cm) 1 ∧
      GapOrder (LFinf cm (bSigma s f)) 1 := by sorry

end MFHeisGibbs
