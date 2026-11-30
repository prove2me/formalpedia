-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFp.invT_invT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:07:45.555143+00:00
-- url     : https://prove2.me/submissions/f16e6f7b-f859-4da3-97d5-93b562dacb3f

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
import Theorems.hex_68.hex_53.Thm_DiscreteGroups_sglob_DzFp_invT_val_apply
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {R : Type} [CommRing R]
namespace DiscreteGroups.sglob.DzFp
theorem _root_.solution {n : ℕ} (y : GL (Fin n) R) : GlobalTheory.CuspRep.invT n R (GlobalTheory.CuspRep.invT n R y) = y := by
  ext i j
  rw [invT_val_apply, show (GlobalTheory.CuspRep.invT n R y)⁻¹ = GlobalTheory.CuspRep.invT n R y⁻¹ from (map_inv _ y).symm,
    invT_val_apply, inv_inv]
end DiscreteGroups.sglob.DzFp
