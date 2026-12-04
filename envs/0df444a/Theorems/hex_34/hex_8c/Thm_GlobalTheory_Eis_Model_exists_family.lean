-- Prove2me | Theorems.hex_34.hex_8c.Thm_GlobalTheory_Eis_Model_exists_family
-- name    : GlobalTheory.Eis.Model.exists_family
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:17:57.469984+00:00
-- url     : https://prove2.me/theorems/348ce74d-3388-5579-a84e-2bb634380ece
-- title:
--   Model: exists family
-- statement:
--   The Model construction uses the exists family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsHaarZetaValueAt.lean#L38-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsHaarZetaValueAt.lean#L38-L52

import Mathlib
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_e7.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsHaarZetaValueAt
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Model
open scoped NNReal ENNReal ComplexConjugate
open Filter Topology Set MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D) (m : Measure (GA D V)) [m.IsHaarMeasure]

theorem GlobalTheory.Eis.Model.exists_family (c : ℂ → ℂ) : ∃ Φ : ℂ → GA D (dblSp V) → ℂ, (∀ s g, eis V (Φ s) g = c s) ∧
    IsZetaFamily V 1 m Φ 1 1 ∧ ∀ s, zeta V 1 m Φ 1 1 s = c s * ((autMeasure V m).real univ : ℝ) ^ 2 := by sorry
