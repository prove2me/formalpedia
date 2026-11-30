-- Prove2me | solution 1 for GlobalTheory.T.thetaTranslate_combination_coef_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:03:24.909441+00:00
-- url     : https://prove2.me/submissions/943109a6-124e-47ff-8e96-d9ce5c4634ce

import Mathlib
import Definitions.hex_e0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateCombinationCoefEqZero
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_c1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateCombinationCoefEqZeroStatement
import Theorems.hex_bd.hex_76.Thm_GlobalTheory_ThetaTranslateCoef_coef_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (T : Tor D) (N N' : ℕ) (A : AddSubgroup (VC D N N')), Nice D T A → ∀ e ∈ ThSp D T A, e ≠ 0 → ∀ (ι : Type) [Fintype ι] (a : ι → ℂ) (z : ι → VC D N N'), (∀ v, ∑ i, a i * Wd D T (z i) e v = 0) → ∑ i, (if z i ∈ A then a i else 0) = 0 := by
  first | exact @GlobalTheory.ThetaTranslateCoef.coef_eq_zero | exact GlobalTheory.ThetaTranslateCoef.coef_eq_zero | (intros; apply GlobalTheory.ThetaTranslateCoef.coef_eq_zero <;> assumption)
end _root_.GlobalTheory.T
