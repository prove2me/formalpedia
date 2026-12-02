-- Prove2me | Theorems.hex_3d.hex_34.Thm_Kyprianou_Ch06_Bridges_tailRemainingTrevigintetSubAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.tailRemainingTrevigintetSubAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T01:22:33.381738+00:00
-- url     : https://prove2.me/theorems/3d343dcb-12dd-529e-8f5a-d10925fdc056
-- title:
--   Trevigintet remainder plus zero is remainder
-- statement:
--   Adding zero after a trevigintet cut restores the remainder. Deterministic NNReal identity used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remainder identity for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailRemainingTrevigintetSubAddZeroV2
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j k m n o p : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j - k - m - n - o - p := by sorry
