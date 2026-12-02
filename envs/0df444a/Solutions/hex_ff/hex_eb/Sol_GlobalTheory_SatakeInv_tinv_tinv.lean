-- Prove2me | solution 1 for GlobalTheory.SatakeInv.tinv_tinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:38:35.423903+00:00
-- url     : https://prove2.me/submissions/0db1da4e-a36c-4c20-b00b-07f575b4b62c

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Theorems.hex_ab.hex_db.Thm_GlobalTheory_SatakeInv_tinv_val
import Theorems.hex_f1.hex_dc.Thm_GlobalTheory_SatakeInv_tinv_inv_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatakeInv
open Matrix
variable {K : Type} [Field K] {r : ℕ}
namespace GlobalTheory.SatakeInv
theorem _root_.solution (g : GL (Fin r) K) : tinv (tinv g) = g := by
  ext : 1
  rw [tinv_val, tinv_inv_val, transpose_transpose]
end GlobalTheory.SatakeInv
