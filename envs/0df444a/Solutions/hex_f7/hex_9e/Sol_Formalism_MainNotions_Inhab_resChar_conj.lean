-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.resChar_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:25:47.879731+00:00
-- url     : https://prove2.me/submissions/da63ad80-a105-495a-8f67-915a4130139b

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Theorems.hex_11.hex_dd.Thm_Formalism_MainNotions_Inhab_eq_resChar_of_mem
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain
variable (D : D7)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (w : D.what₂.places.Pl) :
    D.what₂.places.resChar (D.what₂.places.conj w) = D.what₂.places.resChar w := by
  apply eq_resChar_of_mem D _ _ (D.what₂.places.resChar_prime w)
  apply natCast_mem_of_val_pos D _ _ (D.what₂.places.resChar_prime w).ne_zero
  rw [D.conj_val, star_natCast, D.what₂.places.val_resChar]
  exact_mod_cast D.what₂.places.ramIdx_pos w
end Formalism.MainNotions.Inhab
