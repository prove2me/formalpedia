-- Prove2me | Theorems.hex_3d.hex_98.Thm_GlobalTheory_TameLabel_exists_gen
-- name    : GlobalTheory.TameLabel.exists_gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:16:29.167551+00:00
-- url     : https://prove2.me/theorems/3d98bbfb-117b-502c-9e25-d2c272c998a9
-- title:
--   Tame Label: exists gen
-- statement:
--   The Tame Label construction uses the exists gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameLabelsOfGenerator.lean#L36-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameLabelsOfGenerator.lean#L36-L59

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameLabelsOfGenerator
import Theorems.hex_59.hex_3f.Thm_GlobalTheory_GLp_Model_exists_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel
open GlobalTheory GlobalTheory.TameLabel
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.TameLabel.exists_gen (L : GlobalTheory.GLq.LabelDatum p) : ∃ g : (ZMod p)ˣ, orderOf g = p - 1 ∧
    ∀ (χ : (ZMod p)ˣ →* ℂˣ) (a : (ZMod p)ˣ), LabelsTame L χ a ↔ χ g = teichU L a := by sorry
