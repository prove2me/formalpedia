-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_EV_ne_ec79addb10a7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:04:10.730771+00:00
-- url     : https://prove2.me/submissions/4d31e2a2-61df-495e-9683-c4c0c142562b

import Definitions.hex_18.hex_5b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevE
import Definitions.hex_ac.hex_11.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevA
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ae.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsLat
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Theorems.hex_3c.hex_ae.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eval_EV_97b3e2b3284f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : EV P ≠ 0 := by
  intro h
  have := eval_EV P
  rw [h, map_zero] at this
  exact zero_ne_one this
end Formalism.BasicNotions.Examples₂.NZ
