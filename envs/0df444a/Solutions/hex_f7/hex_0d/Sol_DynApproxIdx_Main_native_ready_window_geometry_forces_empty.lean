-- Prove2me | solution 1 for DynApproxIdx.Main.native_ready_window_geometry_forces_empty
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T01:28:24.826696+00:00
-- url     : https://prove2.me/submissions/ccd735b4-633b-40c7-a6c0-f0edf7f7cbd6

import Definitions.hex_68.hex_2f.Def_DynApproxIdx_Main_NativeReadyWindowGeometryForcesEmpty

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeExecutePatchPair DynApproxIdx.Main.NativePatchWindowLoad
open DynApproxIdx.Main.NativeRunBoundaries DynApproxIdx.Main.NativeReadyWindowGeometryForcesEmpty

theorem solution : NativeReadyWindowGeometryForcesEmpty.Spec := by
  intro bits σ B top root e x w side t L c hready hsource hlimit
  rcases hready with ⟨_, _, hinput, _, _, _, _, _, _⟩
  rcases hinput.capacity with ⟨_, hspace, _⟩
  have hnarrow : (narrow e.lower e.upper x.ids).length =
      e.lower.toList.length+x.ids.length+e.upper.toList.length := by
    simp [narrow, one] <;> omega
  rw [hsource, hlimit, hnarrow] at hspace
  omega
