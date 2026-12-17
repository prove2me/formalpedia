-- Prove2me | solution 1 for GlobalTheory.T.truncated_potential_vanishes_far
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:08:58.171199+00:00
-- url     : https://prove2.me/submissions/366e10fa-354e-43c5-9d5d-972750d919c9

import Mathlib
import Definitions.hex_d8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialVanishesFar
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialVanishesFarStatement
import Theorems.hex_7f.hex_f3.Thm_GlobalTheory_ChgZeroFar_phR_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ O _ T _ _ => ∀ c u σ (R : ℝ), 2 ≤ R → ∀ x, x ∉ (T.M c).Z σ → R ^ 3 ≤ (T.M c).r σ x → (T.F c).phR R u σ x = 0 := by
  first | exact @GlobalTheory.ChgZeroFar.phR_eq_zero | exact GlobalTheory.ChgZeroFar.phR_eq_zero | (intros; apply GlobalTheory.ChgZeroFar.phR_eq_zero <;> assumption)
end _root_.GlobalTheory.T
