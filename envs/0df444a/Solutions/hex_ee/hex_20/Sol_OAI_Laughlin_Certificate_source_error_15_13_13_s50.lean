-- Prove2me | solution 1 for OAI.Laughlin.Certificate.source_error_15_13_13_s50
-- status  : ACCEPTED   (prove)
-- author  : @Nihal
-- created : 2026-11-01T12:02:56.654915+00:00
-- url     : https://prove2.me/submissions/46526d18-df4b-4709-adf7-83ffe66a9d92

import Mathlib
import Definitions.hex_01.hex_e5.Def_OAIQ050L010

open OAI.Laughlin.Certificate

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem solution : Y 15 13 13 = (-13385634727914986582216457/32768000000000000 : ℚ) :=
  by
  have hU0 : U 1 2 0 0 = 0 := by decide
  have hU1 : U 1 2 1 0 = 0 := by decide
  have hU2 : U 1 2 1 1 = 0 := by decide
  have hU3 : U 1 2 2 0 = 1 := by decide
  have hU4 : U 1 2 2 1 = -2 := by decide
  have hU5 : U 1 2 2 2 = 1 := by decide
  have hU6 : U 1 2 3 0 = 1 := by decide
  have hU7 : U 1 2 3 1 = -1 := by decide
  have hU8 : U 1 2 3 2 = -1 := by decide
  have hU9 : U 1 2 3 3 = 1 := by decide
  have hU10 : U 1 2 4 1 = 0 := by decide
  have hU11 : U 1 2 4 2 = -2 := by decide
  have hU12 : U 1 2 4 3 = 0 := by decide
  have hU13 : U 1 2 4 4 = 1 := by decide
  have hU14 : U 1 2 5 2 = -2 := by decide
  have hU15 : U 1 2 5 3 = -2 := by decide
  have hU16 : U 1 2 5 4 = 1 := by decide
  have hU17 : U 1 2 5 5 = 1 := by decide
  have hU18 : U 1 2 6 3 = -4 := by decide
  have hU19 : U 1 2 6 4 = -1 := by decide
  have hU20 : U 1 2 6 5 = 2 := by decide
  have hU21 : U 1 2 6 6 = 1 := by decide
  have hU22 : U 1 2 7 4 = -5 := by decide
  have hU23 : U 1 2 7 5 = 1 := by decide
  have hU24 : U 1 2 7 6 = 3 := by decide
  have hU25 : U 1 2 7 7 = 1 := by decide
  have hU26 : U 1 2 8 5 = -4 := by decide
  have hU27 : U 1 2 8 6 = 4 := by decide
  have hU28 : U 1 2 8 7 = 4 := by decide
  have hU29 : U 1 2 10 7 = 8 := by decide
  have hU30 : U 1 13 13 5 = 1287 := by decide
  have hU31 : U 1 13 13 6 = -1716 := by decide
  have hU32 : U 1 13 13 7 = 1716 := by decide
  have hU33 : U 1 13 13 8 = -1287 := by decide
  have hU34 : U 1 13 14 6 = -429 := by decide
  have hU35 : U 1 13 14 7 = 0 := by decide
  have hU36 : U 1 13 14 8 = 429 := by decide
  have hU37 : U 1 13 15 7 = -429 := by decide
  have hU38 : U 1 13 15 8 = 429 := by decide
  have hU39 : U 1 13 16 8 = 0 := by decide
  simp only [OAI.Laughlin.Certificate.Y, OAI.Laughlin.Certificate.rows,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [OAI.Laughlin.Certificate.yRow,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [OAI.Laughlin.Certificate.yEntry, OAI.Laughlin.Certificate.V]
  simp only [hU0, hU1, hU2, hU3, hU4, hU5, hU6, hU7, hU8, hU9, hU10, hU11, hU12, hU13, hU14, hU15, hU16, hU17, hU18, hU19, hU20, hU21, hU22, hU23, hU24, hU25, hU26, hU27, hU28, hU29, hU30, hU31, hU32, hU33, hU34, hU35, hU36, hU37, hU38, hU39]
  norm_num
