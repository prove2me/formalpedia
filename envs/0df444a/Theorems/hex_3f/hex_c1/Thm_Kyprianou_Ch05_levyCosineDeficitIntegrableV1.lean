-- Prove2me | Theorems.hex_3f.hex_c1.Thm_Kyprianou_Ch05_levyCosineDeficitIntegrableV1
-- name    : Kyprianou.Ch05.levyCosineDeficitIntegrableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:04:03.131327+00:00
-- url     : https://prove2.me/theorems/3fc1e404-9a07-5ea9-83b2-c2f81d437008
-- title:
--   Integrability of the cosine deficit under any Levy measure
-- statement:
--   The negative real part of the integrable compensated Lévy integrand is the nonnegative cosine deficit.
-- source:
--   Kyprianou (2006), Exercise 5.9; characteristic-function Wiener argument.

import Mathlib
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.levyCosineDeficitIntegrableV1
    (ν : Measure ℝ) (hν : IsLevyMeasure ν) (u : ℝ) :
    Integrable (fun z => 1 - Real.cos (u * z)) ν := by sorry
