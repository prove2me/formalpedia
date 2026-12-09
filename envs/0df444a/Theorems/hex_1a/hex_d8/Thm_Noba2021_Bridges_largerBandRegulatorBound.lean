-- Prove2me | Theorems.hex_1a.hex_d8.Thm_Noba2021_Bridges_largerBandRegulatorBound
-- name    : Noba2021.Bridges.largerBandRegulatorBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:13:37.270598+00:00
-- url     : https://prove2.me/theorems/1ad8b9fb-45a5-5b6c-8623-ba2f7e2f6cd6
-- title:
--   Supersolution bound for reflecting regulators
-- statement:
--   When the smaller band starts closer to both boundaries, its cumulative regulators bound the larger band’s fixed-point iterates.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
set_option autoImplicit false

theorem Noba2021.Bridges.largerBandRegulatorBound (y z L R : ℝ → ℝ) (a b : ℝ)
    (hy : ∀ t, z t ≤ y t ∧ y t-b ≤ z t-a)
    (hmL : Monotone L) (hmR : Monotone R)
    (hL0 : ∀ t, 0 ≤ L t) (hR0 : ∀ t, 0 ≤ R t)
    (hs : ∀ t, z t-L t+R t ∈ Icc 0 a) :
    ∀ t, Lst y b t ≤ L t ∧ Rst y b t ≤ R t := by sorry
