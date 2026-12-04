-- Prove2me | solution 1 for GlobalTheory.Eis.Model.exists_haar_zetaValueAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:40:29.417109+00:00
-- url     : https://prove2.me/submissions/963efbda-92e0-4b9f-bcbc-4c19c08204e3

import Mathlib
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_e7.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsHaarZetaValueAt
import Theorems.hex_9f.hex_b3.Thm_GlobalTheory_Eis_Model_exists_zetaValueAt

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
omit m
namespace GlobalTheory.Eis.Model
theorem _root_.solution (s₀ z : ℂ) : ∃ (m : Measure (GA D V)) (_ : m.IsHaarMeasure) (Φ : ℂ → GA D (dblSp V) → ℂ),
    ZetaValueAt V 1 m Φ 1 1 s₀ z ∧ ∀ c ≠ z, ¬ ZetaValueAt V 1 m Φ 1 1 s₀ c :=
  let ⟨Φ, h⟩ := exists_zetaValueAt V Measure.haar s₀ z
  ⟨Measure.haar, inferInstance, Φ, h.2.1, h.2.2.2.2⟩
end GlobalTheory.Eis.Model
