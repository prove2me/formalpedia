-- Prove2me | Theorems.hex_26.hex_ae.Thm_GlobalTheory_Amp_NormalEx_herm_split
-- name    : GlobalTheory.Amp.NormalEx.herm_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:51:09.59363+00:00
-- url     : https://prove2.me/theorems/26aee30f-1cb4-5e45-ad08-30a2d45b4c56
-- title:
--   Normal Ex: herm split
-- statement:
--   The Normal Ex construction uses the herm split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRadicalNormalFormPairOfFlags.lean#L117-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRadicalNormalFormPairOfFlags.lean#L117-L122

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRadicalNormalFormPairOfFlags
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.Rad
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NormalEx
variable {k r : ℕ}

theorem GlobalTheory.Amp.NormalEx.herm_split (v w : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) v w = ∑ a, star (w (eI k r a)) * v (esI k r a) +
      herm (Hb k) (fun j => v (wI k r j)) (fun j => w (wI k r j)) + ∑ a, star (w (esI k r a)) * v (eI k r a) := by sorry
