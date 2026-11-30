-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_ParameterChoice__LaG_pos_35bf80ae4552
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:53:16.962746+00:00
-- url     : https://prove2.me/submissions/8530e067-3b6e-4e27-a2b0-3eca5a8476f3

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Theorems.hex_ef.hex_b4.Thm_P2M_Formalism_BasicNotions_Scale_b__pos_5d75e43c1a7c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.FrobeniusOrbits
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.ParameterChoice'
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.BasicNotions.ParameterChoice'
theorem _root_.solution (P : ParameterChoice' D L) : 0 < L.LaG := by
  have hk : (0 : ℝ) < D.R.k := by linarith [P.five_le_k]
  have h1 : 0 < L.LaG * L.sc.b' / D.R.k := by linarith [P.S_le, L.Sc_pos]
  have h2 : 0 < L.LaG * L.sc.b' := by
    have := mul_pos h1 hk
    rwa [div_mul_cancel₀ _ hk.ne'] at this
  exact (pos_iff_pos_of_mul_pos h2).mpr L.sc.b'_pos
end Formalism.BasicNotions.ParameterChoice'
