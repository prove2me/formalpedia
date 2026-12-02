-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_standardBaseSide_latticeDefined_db34b7820e04
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:40:19.277879+00:00
-- url     : https://prove2.me/submissions/3eede25e-e642-44a7-b724-47d5558afe68

import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_ea.hex_97.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowB
import Theorems.hex_35.hex_55.Thm_P2M_Formalism_BasicNotions_Examples__NZ_stdSide_rrDef_19a5a76396bf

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
variable (D : D7) (c : CentralCharacterOne D) (hO : OFull D) {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ EE)
include hO
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : (standardBaseSide D c).s.RRDef := stdSide_rrDef D c hO _
end Formalism.BasicNotions.Examples₂.NZ
