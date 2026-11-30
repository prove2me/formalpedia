-- Prove2me | solution 1 for GlobalTheory.T.ncard_realGenerated_ideals_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:10:52.091645+00:00
-- url     : https://prove2.me/submissions/43051cbc-f086-4d9b-bce0-f461b22bf150

import Mathlib
import Definitions.hex_d4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardRealGeneratedIdealsLe
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_ff.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardRealGeneratedIdealsLeStatement
import Theorems.hex_11.hex_9d.Thm_GlobalTheory_RealIdealCount_ncard_real_ideals_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [StarRing E], Formalism.HermitianLatticesTheory.IsCMUnram E → ∀ Y : ℝ, 1 ≤ Y → {𝔫 : Ideal (𝓞 E) | 𝔫 ≠ ⊥ ∧ 𝔫 = Ideal.span {t | t ∈ 𝔫 ∧ star (t : E) = t} ∧ (Ideal.absNorm 𝔫 : ℝ) ≤ Y ^ 2}.Finite ∧ (({𝔫 : Ideal (𝓞 E) | 𝔫 ≠ ⊥ ∧ 𝔫 = Ideal.span {t | t ∈ 𝔫 ∧ star (t : E) = t} ∧ (Ideal.absNorm 𝔫 : ℝ) ≤ Y ^ 2}.ncard : ℕ) : ℝ) ≤ Y * (1 + Real.log Y) ^ Formalism.HermitianLatticesTheory.fDeg E := by
  first | exact @GlobalTheory.RealIdealCount.ncard_real_ideals_le | exact GlobalTheory.RealIdealCount.ncard_real_ideals_le | (intros; apply GlobalTheory.RealIdealCount.ncard_real_ideals_le <;> assumption)
end _root_.GlobalTheory.T
