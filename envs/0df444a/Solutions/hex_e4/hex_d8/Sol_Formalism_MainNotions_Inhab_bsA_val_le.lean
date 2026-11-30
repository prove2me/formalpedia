-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.bsA_val_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:37:52.402132+00:00
-- url     : https://prove2.me/submissions/fcf90650-579a-4891-891a-c1a30168598e

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Theorems.hex_32.hex_30.Thm_Formalism_MainNotions_Inhab_bsA_val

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
variable {φ : Formalism.HC.Frame}
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (h t : φ.A) (i : ℕ) : (bsA h t).val ≤ (t + i • h).val := by
  rw [bsA_val]
  unfold bsVA
  exact Nat.sInf_le ⟨i, rfl⟩
end Formalism.MainNotions.Inhab
