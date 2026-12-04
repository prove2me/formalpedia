-- Prove2me | Theorems.hex_01.hex_33.Thm_Formalism_L2_SG_Pf_RelChar_z_mem_perp
-- name    : Formalism.L2.SG.Pf.RelChar.z_mem_perp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:06:40.137863+00:00
-- url     : https://prove2.me/theorems/0133056b-6597-55fa-b957-96aee9dfb8d1
-- title:
--   Rel Char: z mem perp
-- statement:
--   The Rel Char construction uses the z mem perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RelCharPfRat.lean#L64-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RelCharPfRat.lean#L64-L75

import Mathlib
import Definitions.hex_c1.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelCharPf
import Definitions.hex_d5.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_NonRelCharCHolds
import Definitions.hex_1e.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMemConj
import Definitions.hex_3c.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMemFlag
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_34.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellFin
import Definitions.hex_bb.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelCharPfRat
import Theorems.hex_e2.hex_20.Thm_Formalism_MainNotions_BridgeLemma_z_mem_perp
import Theorems.hex_f7.hex_65.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_z_mem_perp
import Theorems.hex_a4.hex_e3.Thm_PI_UnitaryGroupMassFormula_InSRelevantW_z_mem_perp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.UnipB Formalism.L2.SG.Pf.Unip
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Level Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish Formalism.L2.SG.NonRelPf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}

theorem Formalism.L2.SG.Pf.RelChar.z_mem_perp (F : FlagG S r T) : F.z ∈ perpS S F.X := by sorry
