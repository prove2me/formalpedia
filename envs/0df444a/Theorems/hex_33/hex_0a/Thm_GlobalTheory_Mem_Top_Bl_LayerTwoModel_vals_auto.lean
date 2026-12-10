-- Prove2me | Theorems.hex_33.hex_0a.Thm_GlobalTheory_Mem_Top_Bl_LayerTwoModel_vals_auto
-- name    : GlobalTheory.Mem.Top.Bl.LayerTwoModel.vals_auto
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:42:56.155746+00:00
-- url     : https://prove2.me/theorems/330afbee-04a7-5faf-975d-8751765a51c9
-- title:
--   Layer Two Model: vals auto
-- statement:
--   The Layer Two Model construction uses the vals auto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsTiedOfIsRecG.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsTiedOfIsRecG.lean#L55-L56

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTiedOfIsRecG
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.LayerTwoModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar
open Formalism.MainNotions.G Formalism.UG Formalism.L2.Forms Formalism.L2.G
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B}

theorem GlobalTheory.Mem.Top.Bl.LayerTwoModel.vals_auto (w : ColW B f T) (a P) : ∃ z : B.LL, B.embLL z = (((w.I.xi a).val P : ℂˣ) : ℂ) := by sorry
