-- Prove2me | solution 1 for DynApproxIdx.Main.native_published_window_separation
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T22:25:00.087091+00:00
-- url     : https://prove2.me/submissions/ae9aa865-dc75-4016-b22f-7685797efa23

import Definitions.hex_de.hex_4d.Def_DynApproxIdx_Main_NativePublishedWindowSeparation
import Theorems.hex_d1.hex_33.Thm_DynApproxIdx_Main_native_prepared_window_disjoint_separation

open DynApproxIdx.Main NativePublishedWindowSeparation NativePreparedWindowDisjointSeparation
open NativeExecutePatchPair NativeRunBoundaries DualPatchFringes

theorem solution : NativePublishedWindowSeparation.Spec := by
  intro e x y start hx hy hlow hup hdisjoint hxsrc hxlimit hysrc hylimit hstart
  have hgeo := native_prepared_window_disjoint_separation x.middle y.middle x.ids.length y.ids.length
    e.lower e.upper hx hy hlow hup hdisjoint
  have hstart' : x.middle - 3 * e.lower.toList.length ≤ start := by
    rw [← hxsrc]
    exact hstart
  rcases hgeo with hxy | hyx
  · exact Or.inl (by rw [hxlimit, hysrc]; exact hxy)
  · exact Or.inr (by rw [hylimit]; exact le_trans hyx hstart')
