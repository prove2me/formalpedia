-- Prove2me | solution 1 for Formalism.BasicNotions.FOrb_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:36:10.441678+00:00
-- url     : https://prove2.me/submissions/a4e38d2e-d35d-4a5d-ad7a-87c5ce55fa39

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Theorems.hex_3c.hex_9d.Thm_Formalism_BasicNotions_posPl_add
import Theorems.hex_f7.hex_73.Thm_Formalism_BasicNotions_posPl_mod
import Theorems.hex_d2.hex_7b.Thm_Formalism_BasicNotions_lpF_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.FrobeniusOrbits Formalism.MainNotions.G
open scoped BigOperators
namespace Formalism.BasicNotions
theorem _root_.solution (D : D7) (j p : ℕ) (z : Bool × HH D) (e : ℕ) : FOrb D j p (posPl D p z e) = FOrb D j p z := by
  unfold FOrb
  rw [← lpF_shift p (nP D p) (fun s => ((D.R.k : ℝ) - 1) * wPl D j (posPl D p z s.val)) (e : ZMod (nP D p))]
  congr 1
  funext s
  rw [posPl_add, ZMod.val_add, ZMod.val_natCast, posPl_mod, ← posPl_add D p z s.val, posPl_mod, posPl_add,
    add_comm]
end Formalism.BasicNotions
