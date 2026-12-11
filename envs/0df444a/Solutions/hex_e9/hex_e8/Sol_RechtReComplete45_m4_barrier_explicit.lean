-- Prove2me | solution 1 for RechtReComplete45.m4_barrier_explicit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:56:57.007808+00:00
-- url     : https://prove2.me/submissions/3cb13c5a-e26f-4270-a944-da16ba9a9029

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z
open RechtReComplete45

theorem solution : fact 4 = 24 ∧ fact 4 > 0 ∧ -fact 4 < 0 := by decide
