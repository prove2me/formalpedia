-- Prove2me | solution 1 for TunnellMap.mem_sourceRosterExec_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T16:37:05.550318+00:00
-- url     : https://prove2.me/submissions/cb047b95-df69-4149-9f1c-321a48032dbf

import Definitions.hex_f6.hex_4d.Def_TunnellMap_RecordDeferredAcceptanceCorrect
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
import Definitions.hex_eb.hex_8b.Def_TunnellMap_Finiteness
import Definitions.hex_74.hex_69.Def_TunnellMap_KernelArith
import Definitions.hex_b6.hex_0b.Def_TunnellMap_ComputableRoster
import Theorems.hex_07.hex_67.Thm_TunnellMap_mem_sourceRosterUnsorted_iff

set_option autoImplicit true
open TunnellMap
namespace TunnellMap
theorem _root_.solution {n : ℤ} (x : BResidual n) :
    x ∈ sourceRosterExec n ↔ IsSourceRosterTriple n x.1.1 := by
  rw [sourceRosterExec, (List.perm_insertionSort _ _).mem_iff, List.mem_dedup,
    mem_sourceRosterUnsorted_iff]
end TunnellMap
