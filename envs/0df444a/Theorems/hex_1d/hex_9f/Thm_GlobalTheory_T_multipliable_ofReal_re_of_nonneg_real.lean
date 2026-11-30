-- Prove2me | Theorems.hex_1d.hex_9f.Thm_GlobalTheory_T_multipliable_ofReal_re_of_nonneg_real
-- name    : GlobalTheory.T.multipliable_ofReal_re_of_nonneg_real
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:08:32.854129+00:00
-- url     : https://prove2.me/theorems/1d9f1b1d-ebe3-5405-9c40-4b8d4c9e8b91
-- title:
--   T: multipliable of Real re of nonneg real
-- statement:
--   The T construction uses the multipliable of Real re of nonneg real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MultipliableOfRealReOfComplexStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MultipliableOfRealReOfComplexStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MultipliableOfRealReOfComplex
import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_1b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MultipliableOfRealReOfComplexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.multipliable_ofReal_re_of_nonneg_real : ∀ (ι : Type) (c : ι → ℂ), Multipliable c → (∀ i, (c i).im = 0 ∧ 0 ≤ (c i).re) → Multipliable (fun i => ENNReal.ofReal (c i).re) ∧ ∏' i, ENNReal.ofReal (c i).re = ENNReal.ofReal (∏' i, c i).re := by sorry
