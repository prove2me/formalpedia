-- Prove2me | Theorems.hex_1c.hex_6e.Thm_GlobalTheory_T_member_preserved_large_grid
-- name    : GlobalTheory.T.member_preserved_large_grid
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:33:36.225187+00:00
-- url     : https://prove2.me/theorems/1c6e4178-b1f4-58b7-8791-d4cb33644f1f
-- title:
--   T: member preserved large grid
-- statement:
--   The T construction uses the member preserved large grid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemberPreservedLargeGridStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemberPreservedLargeGridStatement.lean#L12-L13

import Mathlib
import Definitions.hex_68.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberPreservedLargeGrid
import Definitions.hex_bd.hex_53.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GKeyFin
import Definitions.hex_53.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowRatW
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionMv
import Definitions.hex_69.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberPreservedLargeGridStatement
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.RowEx GlobalTheory.Mem.LiteralAutomorphy
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.member_preserved_large_grid : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (N : NExt hL) (S : SExt) (Γ : GeoP) (A : AtP), EvLgG A → MemberE (prmR N S Γ).s → MemberE (prmR (NEa hL N A) S Γ).s := by sorry
