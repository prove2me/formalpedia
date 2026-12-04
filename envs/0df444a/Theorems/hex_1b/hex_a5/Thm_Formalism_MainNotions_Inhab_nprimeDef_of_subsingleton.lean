-- Prove2me | Theorems.hex_1b.hex_a5.Thm_Formalism_MainNotions_Inhab_nprimeDef_of_subsingleton
-- name    : Formalism.MainNotions.Inhab.nprimeDef_of_subsingleton
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:00:13.001694+00:00
-- url     : https://prove2.me/theorems/1ba55212-fdf0-58ba-89d8-e91324c77e23
-- title:
--   Inhab: nprime Def of subsingleton
-- statement:
--   The Inhab construction uses the nprime Def of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraZero.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraZero.lean#L17-L18

import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_f2.hex_00.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleClassGroupCardPos
import Definitions.hex_1e.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraZero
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
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField IsDedekindDomain

theorem Formalism.MainNotions.Inhab.nprimeDef_of_subsingleton (D : D7) (L : SizeData₂ D) [∀ u, Subsingleton (D.div.Nu u).V] :
    DV.NprimeDef D L := by sorry
