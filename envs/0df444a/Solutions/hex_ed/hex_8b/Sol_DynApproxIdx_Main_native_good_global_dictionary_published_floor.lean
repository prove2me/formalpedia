-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_global_dictionary_published_floor
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T06:47:03.015809+00:00
-- url     : https://prove2.me/submissions/b069735f-74e7-4b83-97d3-88f0acb6b02d

import Definitions.hex_4e.hex_d1.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryPublishedFloor

open DynApproxIdx.Main
open NativeGoodGlobalDictionaryPublishedFloor NativeExecuteEditLayer NativeExecuteEditLayerOrigin
open NumericParsePass OrderedNameTable SignatureArena SignatureProvenance TemporarySideJournal

theorem solution : NativeGoodGlobalDictionaryPublishedFloor.Spec := by
  intro bits σ p wo wn root u v hTop hFloor hPublished i hi
  rcases hPublished with ⟨_, hBound, hReuse⟩
  by_cases hOld : i < p.current.top
  · exact hFloor i (hReuse i hi hOld)
  · have hNonnegative := hBound i hi
    omega
