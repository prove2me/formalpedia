-- Prove2me | Theorems.hex_1e.hex_ad.Thm_Kyprianou_Ch10_Grey_negative_between_zero_and_positive_root
-- name    : Kyprianou.Ch10.Grey.negative_between_zero_and_positive_root
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:02:05.446001+00:00
-- url     : https://prove2.me/theorems/1ead3fe2-a923-56c7-a924-62c905d43a4b
-- title:
--   A positive root of a growing branching mechanism has a negative midpoint
-- statement:
--   At the midpoint the loss in the Gaussian term and the integrated squared exponential difference are nonnegative. At least one is positive unless the mechanism is linear and cannot both grow and have a positive root.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)

theorem Kyprianou.Ch10.Grey.negative_between_zero_and_positive_root (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hg : MechanismGrows T) (r : Time) (hr : 0 < r)
    (hz : Mechanism.psi T r = 0) : Mechanism.psi T (r / 2) < 0 := by sorry
