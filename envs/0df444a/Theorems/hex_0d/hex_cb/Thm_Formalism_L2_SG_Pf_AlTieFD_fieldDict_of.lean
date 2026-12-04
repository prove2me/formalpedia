-- Prove2me | Theorems.hex_0d.hex_cb.Thm_Formalism_L2_SG_Pf_AlTieFD_fieldDict_of
-- name    : Formalism.L2.SG.Pf.AlTieFD.fieldDict_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:56:05.12021+00:00
-- url     : https://prove2.me/theorems/0dcb4795-cab4-5553-b16a-f7dd251d1085
-- title:
--   Al Tie FD: field Dict of
-- statement:
--   The Al Tie FD construction uses the field Dict of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTieFD.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/AlTieFD.lean#L76-L79

import Mathlib
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTiePl
import Definitions.hex_50.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcArith
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_02.hex_bd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FieldDictionaryHolds
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieFD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTieFD
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
  Formalism.L2.SG.Pf.AlTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word)

theorem Formalism.L2.SG.Pf.AlTieFD.fieldDict_of (h3 : EulerProductEta X) (h4 : LocalFactorProduct X u) (h5 : VInvEqHalfRootDiscriminant (D := D)) (h6 : QuadraticInfinitePlaces (D := D)) (h8 : DifferentGeneratorUnit X)
    (h10 : TypedGeneratorProduct X) : Formalism.L2.SG.Pf.NcVal.FieldDict X u u' := by sorry
