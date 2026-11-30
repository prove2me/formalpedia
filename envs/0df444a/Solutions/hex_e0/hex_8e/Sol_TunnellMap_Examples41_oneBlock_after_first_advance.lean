-- Prove2me | solution 1 for TunnellMap.Examples41.oneBlock_after_first_advance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:10:14.334369+00:00
-- url     : https://prove2.me/submissions/4fb4cc84-cece-4516-888b-2995a30dc5ad

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
import Theorems.hex_44.hex_78.Thm_TunnellMap_Examples41_generator_first_advance
import Theorems.hex_82.hex_1a.Thm_TunnellMap_BlockGen_oneBlock_advance
import Theorems.hex_51.hex_e4.Thm_TunnellMap_BlockGen_oneBlock_initial


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000
namespace TunnellMap.Examples41
theorem _root_.solution :
    OneBlock s2 frame41 ⟨6, [genRecord2]⟩ :=
  oneBlock_advance frame41 (oneBlock_initial (s := s2) frame41) generator_first_advance
end TunnellMap.Examples41
