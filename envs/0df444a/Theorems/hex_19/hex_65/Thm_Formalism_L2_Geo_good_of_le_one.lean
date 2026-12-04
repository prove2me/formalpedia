-- Prove2me | Theorems.hex_19.hex_65.Thm_Formalism_L2_Geo_good_of_le_one
-- name    : Formalism.L2.Geo.good_of_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T13:23:57.771227+00:00
-- url     : https://prove2.me/theorems/1965ae5d-ca06-5305-a4cd-1bff556040b1
-- title:
--   Geo: good of le one
-- statement:
--   The Geo construction uses the good of le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/InhabLoc.lean#L685-L693
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/InhabLoc.lean#L685-L693

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_8b.hex_e2.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyBoundaryLocalIff
import Definitions.hex_49.hex_c8.Def_Formalism_LocalToGlobal_LatticeGeometry_InhabLoc
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts NumberField Formalism.MainNotions.DIV.Inh Formalism.MainNotions.DIV.Inh.LocalProvisionModel
variable (D : D7) (r j p : ℕ) (c : CF p) (ρ : ℕ)
variable {D r j p}

theorem Formalism.L2.Geo.good_of_le_one {L : Loc D r j p} (B : BoundaryLocalData.LocB D L) (hp : p ≤ 1) {Z : L.Mdl} (y : L.Pt Z) : L.good y := by sorry
