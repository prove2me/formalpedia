-- Prove2me | Theorems.hex_04.hex_d7.Thm_GlobalTheory_Amp_NormalEx_point_facts
-- name    : GlobalTheory.Amp.NormalEx.point_facts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:17:17.218271+00:00
-- url     : https://prove2.me/theorems/04d7e1e8-7f91-5df2-9cd6-afbd98f63b75
-- title:
--   Normal Ex: point facts
-- statement:
--   The Normal Ex construction uses the point facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRadicalNormalFormPairOfFlags.lean#L79-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRadicalNormalFormPairOfFlags.lean#L79-L113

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

theorem GlobalTheory.Amp.NormalEx.point_facts {r : ℕ} (p : Point ℂ (r + 1)) (Z : Matrix (Fin r) (Fin r) ℂ) (hZ : Z.det ≠ 0)
    (hn : ∀ a b : Fin r, ‖Z a b‖ = ‖ptEntry p.1 a.val b.val‖) :
    BlockAnti (fun a : Fin r => blockIdx p.1 a.val) Z ∧ (∀ a : Fin r, blockIdx p.1 a.val ≠ blockIdx p.1 r) ∧
      ∀ a : Fin r, ptEntry p.1 a.val r = 0 := by sorry
