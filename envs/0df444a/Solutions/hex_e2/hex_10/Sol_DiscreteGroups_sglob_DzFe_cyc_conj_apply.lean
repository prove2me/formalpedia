-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.cyc_conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:18:53.955498+00:00
-- url     : https://prove2.me/submissions/9975a592-1410-4764-8f6f-469fb38ae32f

import Mathlib
import Definitions.hex_c4.hex_9a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCut
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_f9.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCyc
import Theorems.hex_0d.hex_99.Thm_DiscreteGroups_sglob_DzFe_cyc_mul_apply_rot
import Theorems.hex_6e.hex_31.Thm_DiscreteGroups_sglob_DzFe_mul_cycInv_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ}
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution {n : ℕ} (M : GL (Fin n) (ZMod g)) (i l : Fin n) :
    ((cyc g n * M * (cyc g n)⁻¹ : GL (Fin n) (ZMod g)) : Matrix (Fin n) (Fin n) (ZMod g)) i l =
      (M : Matrix (Fin n) (Fin n) (ZMod g)) ((finRotate n)⁻¹ i) ((finRotate n)⁻¹ l) := by
  rw [Units.val_mul, Units.val_mul, mul_cycInv_apply, cyc_mul_apply_rot]
end DiscreteGroups.sglob.DzFe
