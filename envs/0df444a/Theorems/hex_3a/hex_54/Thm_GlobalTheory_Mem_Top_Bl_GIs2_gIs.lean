-- Prove2me | Theorems.hex_3a.hex_54.Thm_GlobalTheory_Mem_Top_Bl_GIs2_gIs
-- name    : GlobalTheory.Mem.Top.Bl.GIs2.gIs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:40:19.659617+00:00
-- url     : https://prove2.me/theorems/3a54fb1e-af21-5017-99c3-685054b4dd5b
-- title:
--   GIs2: g Is
-- statement:
--   The GIs2 construction uses the g Is property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TiedColumnData.lean#L149-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TiedColumnData.lean#L149-L150

import Mathlib
import Definitions.hex_f7.hex_72.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionOfIntro
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_c1.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_FullTiedCBase
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_13.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecThm
import Definitions.hex_c6.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieIwLevTieOf
import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_ac.hex_2b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_SelfDualAtColLevel
import Definitions.hex_bc.hex_e0.Def_Formalism_LocalToGlobal_UnitaryNorms_CharGal
import Definitions.hex_ab.hex_60.Def_Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_5d.hex_33.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilEq
import Definitions.hex_c0.hex_85.Def_Formalism_LocalToGlobal_JointCharacters_SameChr
import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesOm
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}

theorem GlobalTheory.Mem.Top.Bl.GIs2.gIs {w : ColW B f T} {G : GJStage B w.C} (h : GIs2 K w G) : GIs K w G := by sorry
