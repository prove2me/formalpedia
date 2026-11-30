-- Prove2me | solution 1 for TunnellMap.oddMapExecK_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:50:52.995937+00:00
-- url     : https://prove2.me/submissions/26301c88-7b9d-4311-93da-c992a1e0d885

import Definitions.hex_40.hex_65.Def_TunnellMap_KernelPipeline
import Definitions.hex_4e.hex_6b.Def_TunnellMap_ComputableFullMap
import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Theorems.hex_8e.hex_cf.Thm_TunnellMap_RecordDA_residualMapExecK_eq

set_option autoImplicit true
open TunnellMap
variable {n : ℤ}
namespace TunnellMap
theorem _root_.solution (hn : 0 ≤ n) (hnpos : 0 < n) (hsq : Squarefree n)
    (fallback : AResidual n) (fuel : ℕ)
    (hfuel : RecordDA.FuelSuffices hsq fuel) (q : BOddRep n) :
    oddMapExecK hnpos hsq fallback fuel q = oddMapExec hnpos hsq fallback q := by
  unfold oddMapExecK oddMapExec
  by_cases hd : SourceUsedTriple q.1
  · rw [dif_pos hd, dif_pos hd]
  · rw [dif_neg hd, dif_neg hd,
      RecordDA.residualMapExecK_eq hn hnpos hsq fallback fuel hfuel]
end TunnellMap
