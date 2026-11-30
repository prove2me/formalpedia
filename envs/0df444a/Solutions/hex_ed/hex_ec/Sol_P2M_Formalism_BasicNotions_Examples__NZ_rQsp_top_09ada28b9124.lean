-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_rQsp_top_09ada28b9124
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:28:34.970151+00:00
-- url     : https://prove2.me/submissions/96bf63bc-67f6-4c23-94d3-c69480741b7e

import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_33.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowC
import Theorems.hex_0b.hex_7c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_recordBaseSubspace_top_31106ab2eaee
import Theorems.hex_45.hex_9f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_rUsp_bot_ce946946fbc0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {R : Ranks} (D : Rows.Data R)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution {μ} (he : D.eOp μ = LinearMap.id) (hi : Function.Injective (D.iota μ)) : D.Qsp μ = ⊤ := by
  unfold Rows.Data.Qsp; rw [recordBaseSubspace_top D he, rUsp_bot D he hi, Submodule.bot_orthogonal_eq_top, inf_top_eq]
end Formalism.BasicNotions.Examples₂.NZ
