-- Prove2me | Theorems.hex_2e.hex_ba.Thm_GlobalTheory_Mem_Top_GroupRetwisting_lg_of_lgOn
-- name    : GlobalTheory.Mem.Top.GroupRetwisting.lg_of_lgOn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:14:52.560481+00:00
-- url     : https://prove2.me/theorems/2eba157f-e57c-53e1-ac19-4abb64daf361
-- title:
--   Group Retwisting: lg of lg On
-- statement:
--   The Group Retwisting construction uses the lg of lg On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NotBaseCondFalse.lean#L158-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NotBaseCondFalse.lean#L158-L179

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_e1.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RecExGOfRecAtG
import Definitions.hex_9c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpreadLamOfLe
import Definitions.hex_ff.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToMapSurj
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain

theorem GlobalTheory.Mem.Top.GroupRetwisting.lg_of_lgOn {Δ : Pre → Type} {Sm : ∀ B : Pre, Fr B → Δ B → IntermediateField ℚ ℂ → Prop} {K : Ctx}
    {p : ∀ B : Base, Fr B.toPre → Δ B.toPre → TwDat B → Prop} (h : LgOn Sm K p) :
    large₂ K fun B f T => (∃ δ, Sm B.toPre f δ B.KsC) → ∃ δ, Sm B.toPre f δ B.KsC ∧ p B f δ T := by sorry
