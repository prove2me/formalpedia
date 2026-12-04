-- Prove2me | solution 1 for GlobalTheory.ExpAtTypePrimes.stmt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:02:51.099719+00:00
-- url     : https://prove2.me/submissions/598d4c78-773f-4a5e-be56-757363e864d8

import Mathlib
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_3f.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PeriodLowerBounds
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_4d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodBoundIff
import Theorems.hex_6f.hex_1f.Thm_GlobalTheory_ExpAtTypePrimes_linkRam_of
import Theorems.hex_a8.hex_a8.Thm_GlobalTheory_ExpAtTypePrimes_linkNu_of
import Theorems.hex_88.hex_61.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodLowerBounds_expLe_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpAtTypePrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds
namespace GlobalTheory.ExpAtTypePrimes
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds.Stmt := fun _ _ X _ _ _ _ hF hE hC =>
  have h1 := expLe_of hF hE hC
  ⟨h1, fun hP => ⟨linkRam_of h1 hP, linkNu_of X (linkRam_of h1 hP)⟩⟩
end GlobalTheory.ExpAtTypePrimes
