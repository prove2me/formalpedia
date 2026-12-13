-- Prove2me | solution 1 for DynApproxIdx.Main.native_ready_window_size
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T23:00:00.451663+00:00
-- url     : https://prove2.me/submissions/4fbb32e6-e3ba-456e-bc9b-674d9af69530

import Definitions.hex_3a.hex_d5.Def_DynApproxIdx_Main_NativeReadyWindowSize

open DynApproxIdx.Main
open NativeExecutePatchPair NativeRunBoundaries NativeReadyWindowSize NumericParsePass

theorem solution : NativeReadyWindowSize.Spec := by
  intro bits σ B top root which e x w side t L c hready
  rcases hready with ⟨_, _, _, _, hspells, _, _, _, _⟩
  have hlen : x.ids.length = x.text.length := List.Forall₂.length_eq hspells
  have hsize : x.size e = e.lower.toList.length + x.ids.length + e.upper.toList.length := by
    simp [WindowData.size, narrow, one]
    omega
  omega
