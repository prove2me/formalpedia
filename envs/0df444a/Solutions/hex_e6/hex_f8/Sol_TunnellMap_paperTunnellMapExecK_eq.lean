-- Prove2me | solution 1 for TunnellMap.paperTunnellMapExecK_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:00:14.590137+00:00
-- url     : https://prove2.me/submissions/e2611565-09fb-4afc-bccf-5110a1305eb1

import Definitions.hex_40.hex_65.Def_TunnellMap_KernelPipeline
import Definitions.hex_4e.hex_6b.Def_TunnellMap_ComputableFullMap
import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Theorems.hex_d0.hex_38.Thm_TunnellMap_oddMapExecK_eq

set_option autoImplicit true
open TunnellMap
variable {n : ℤ}
namespace TunnellMap
theorem _root_.solution (hn : 0 ≤ n) (hnpos : 0 < n)
    (hsq : Squarefree n) (fallback : AResidual n) (fuel : ℕ)
    (hfuel : RecordDA.FuelSuffices hsq fuel) (p : BRep n) :
    paperTunnellMapExecK hnpos hsq fallback fuel p =
      paperTunnellMapExec hnpos hsq fallback p := by
  unfold paperTunnellMapExecK paperTunnellMapExec
  by_cases h : p.1.z % 2 = 0
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h]
    exact oddMapExecK_eq hn hnpos hsq fallback fuel hfuel
      ⟨p.1, p.2, Int.odd_iff.mpr (by omega)⟩
end TunnellMap
