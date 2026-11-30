-- Prove2me | solution 1 for TunnellMap.Examples41.generator_skips_empty_blocks
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:07:35.587772+00:00
-- url     : https://prove2.me/submissions/ad26fb5a-e334-41b9-b664-b59d952f8b8d

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
import Theorems.hex_a5.hex_ad.Thm_TunnellMap_BlockGen_advanceK_eq


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000
namespace TunnellMap.Examples41
theorem _root_.solution :
    advance s2 frame41 ⟨6, []⟩ = some (genRecord3, ⟨21, [genRecord4]⟩) := by
  rw [← advanceK_eq (n := 41) (s := s2) (by norm_num) frame41 ⟨6, []⟩ (by decide)]
  decide +kernel
end TunnellMap.Examples41
