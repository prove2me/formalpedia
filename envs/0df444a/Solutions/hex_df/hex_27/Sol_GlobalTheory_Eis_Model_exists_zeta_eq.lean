-- Prove2me | solution 1 for GlobalTheory.Eis.Model.exists_zeta_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T19:05:08.761505+00:00
-- url     : https://prove2.me/submissions/3221feb6-384c-4b4e-a2ac-eb69fab7c8ec

import Mathlib
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Definitions.hex_e7.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsHaarZetaValueAt
import Theorems.hex_3f.hex_45.Thm_GlobalTheory_Eis_Model_vol_ne_zero
import Theorems.hex_34.hex_8c.Thm_GlobalTheory_Eis_Model_exists_family
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
namespace GlobalTheory.Eis.Model
theorem _root_.solution (h : ℂ → ℂ) : ∃ Φ, IsZetaFamily V 1 m Φ 1 1 ∧ zeta V 1 m Φ 1 1 = h := by
  obtain ⟨Φ, -, a, b⟩ := exists_family V m fun s => h s / ((autMeasure V m).real univ : ℝ) ^ 2
  exact ⟨Φ, a, funext fun s => (b s).trans (div_mul_cancel₀ _ (pow_ne_zero 2 (vol_ne_zero V m)))⟩
end GlobalTheory.Eis.Model
