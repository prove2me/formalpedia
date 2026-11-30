-- Prove2me | Theorems.hex_3a.hex_d9.Thm_GlobalTheory_Amp_NormalEx_entry_cases
-- name    : GlobalTheory.Amp.NormalEx.entry_cases
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:17:00.436875+00:00
-- url     : https://prove2.me/theorems/3ad9a8c5-ced6-5920-a15e-9d369ec4256d
-- title:
--   Normal Ex: entry cases
-- statement:
--   The Normal Ex construction uses the entry cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRadicalNormalFormPairOfFlags.lean#L34-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRadicalNormalFormPairOfFlags.lean#L34-L46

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

theorem GlobalTheory.Amp.NormalEx.entry_cases (t : ℂ) (s : ℕ) (bs : List (ℂ × ℕ)) (i j : ℕ) (h : ptEntry ((t, s) :: bs) i j ≠ 0) :
    (i < s ∧ i + j + 1 = s ∧ ptEntry ((t, s) :: bs) i j = t) ∨
      (s ≤ i ∧ s ≤ j ∧ ptEntry ((t, s) :: bs) i j = ptEntry bs (i - s) (j - s)) := by sorry
