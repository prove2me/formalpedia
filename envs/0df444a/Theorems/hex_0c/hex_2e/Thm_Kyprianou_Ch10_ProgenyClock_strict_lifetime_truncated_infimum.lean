-- Prove2me | Theorems.hex_0c.hex_2e.Thm_Kyprianou_Ch10_ProgenyClock_strict_lifetime_truncated_infimum
-- name    : Kyprianou.Ch10.ProgenyClock.strict_lifetime_truncated_infimum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T03:20:46.268343+00:00
-- url     : https://prove2.me/theorems/0c2ee2a4-151a-5abd-a4d2-5f566302c817
-- title:
--   The first observation before a strict lifetime is the truncated infimum
-- statement:
--   If the unrestricted infimum is strictly before lifetime, witnesses approaching it can be chosen before lifetime. Otherwise the truncated event is empty.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.strict_lifetime_truncated_infimum
    (S : Set ℝ≥0∞) (l : ℝ≥0∞) :
    sInf (S ∩ Iio l) = if sInf S < l then sInf S else ⊤ := by sorry
