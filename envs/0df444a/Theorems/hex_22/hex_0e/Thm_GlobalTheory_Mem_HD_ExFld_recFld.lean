-- Prove2me | Theorems.hex_22.hex_0e.Thm_GlobalTheory_Mem_HD_ExFld_recFld
-- name    : GlobalTheory.Mem.HD.ExFld.recFld
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:20:27.484235+00:00
-- url     : https://prove2.me/theorems/220e96c9-5648-5222-8804-a50d151ba6ad
-- title:
--   Ex Fld: rec Fld
-- statement:
--   The Ex Fld construction uses the rec Fld property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/HostPins.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/HostPins.lean#L38-L42

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.HD
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Fld NumberField IsDedekindDomain

theorem GlobalTheory.Mem.HD.ExFld.recFld {B : Pre} {f : Fr B} {δ : FieldDat B} {F : IntermediateField ℚ ℂ} (h : ExFld B f δ F)
    (hO : listField δ f ≤ δ.Om) : RecFld B f δ F := by sorry
