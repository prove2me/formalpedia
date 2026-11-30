-- Prove2me | solution 1 for TunnellMap.RecordDA.inverseByRerunExecK_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:41:39.615678+00:00
-- url     : https://prove2.me/submissions/b9088853-147b-4862-ac6a-36740bad3eba

import Definitions.hex_40.hex_65.Def_TunnellMap_KernelPipeline
import Definitions.hex_4e.hex_6b.Def_TunnellMap_ComputableFullMap
import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Theorems.hex_9d.hex_c3.Thm_TunnellMap_RecordDA_terminalRunK_eq

set_option autoImplicit true
open TunnellMap
open TunnellMap.RecordDA
open OrderedGenerator BlockGen
variable {n : ℤ}
namespace TunnellMap.RecordDA
theorem _root_.solution (hn : 0 ≤ n) (hsq : Squarefree n)
    (fallback : BResidual n) (fuel : ℕ) (hfuel : FuelSuffices hsq fuel)
    (y : AResidual n) :
    inverseByRerunExecK hsq fallback fuel y =
      inverseByRerunExec hsq fallback y := by
  rw [inverseByRerunExecK, inverseByRerunExec, terminalRunK_eq hn hsq fuel hfuel]
end TunnellMap.RecordDA
