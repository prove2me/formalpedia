-- Prove2me | Theorems.hex_00.hex_5d.Thm_GlobalTheory_AtG_rowPin_setDivZ
-- name    : GlobalTheory.AtG.rowPin_setDivZ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T12:46:29.514491+00:00
-- url     : https://prove2.me/theorems/005db607-2a72-5181-b0c3-fbf1e71078eb
-- title:
--   At G: row Pin set Div Z
-- statement:
--   The At G construction uses the row Pin set Div Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RowPinSetDivZ.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RowPinSetDivZ.lean#L10-L12

import Mathlib
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_15.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowPinSetDivZ
import Theorems.hex_25.hex_38.Thm_Formalism_L2_DIV_QLocJoint_div
import Theorems.hex_a1.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_div
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mem GlobalTheory.Mem.Col2 NumberField
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.AtG

theorem GlobalTheory.AtG.rowPin_setDivZ : ∀ {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X) (h : I.Ok) (l : I.Laws) (Z : TC.Later B (I.cols l)) (N : ∀ u, Submodule (𝓞 B.LL) (Z.V.div.Nu u).V) (ht : B.Word → ℝ) (a : (I.rec7 l Z).what₂.Tup), GlobalTheory.AtG.RowPin I h l Z a → GlobalTheory.AtG.RowPin I h l (GlobalTheory.Mem.Db.setDivZ Z N ht) a := by sorry
