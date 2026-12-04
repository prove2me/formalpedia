-- Prove2me | Theorems.hex_32.hex_2f.Thm_P2M_GlobalTheory_Mem_Top_RowT_char__8cc40dd42c9b
-- name    : P2M_GlobalTheory_Mem_Top_RowT_char__8cc40dd42c9b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:20:40.318562+00:00
-- url     : https://prove2.me/theorems/322f33a3-c66e-5c7d-bffb-997119266d8f
-- title:
--   P2 M Global Theory Mem Top Row T char  8cc40dd42c9b: P2 M Global Theory Mem Top Row T char  8cc40dd42c9b
-- statement:
--   The P2 M Global Theory Mem Top Row T char  8cc40dd42c9b construction uses the P2 M Global Theory Mem Top Row T char  8cc40dd42c9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EtaJUntw.lean#L459-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EtaJUntw.lean#L459-L459

import Mathlib
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_6a.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EtaJUntw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.Mem NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [instance] RowT.grp RowT.fin RowT.alg
open GlobalTheory.Mem.Top.RowT
variable {D : D7} {fr : CharFrame D} {xi : D.what₂.Tup → HChar D.host.E} (r : RowT D fr xi)

theorem P2M_GlobalTheory_Mem_Top_RowT_char__8cc40dd42c9b : r.R₀.Char r.F₀ := by sorry

alias «GlobalTheory».«Mem».«Top».«RowT».«char₀» := P2M_GlobalTheory_Mem_Top_RowT_char__8cc40dd42c9b
