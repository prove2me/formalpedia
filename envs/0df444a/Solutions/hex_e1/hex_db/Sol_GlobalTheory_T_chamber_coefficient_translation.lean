-- Prove2me | solution 1 for GlobalTheory.T.chamber_coefficient_translation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:31:43.930001+00:00
-- url     : https://prove2.me/submissions/b801a8c6-2f45-452f-9b4d-4f8541403e0e

import Mathlib
import Definitions.hex_2f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChamberCoefficientTranslation
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChamberCoefficientTranslationStatement
import Theorems.hex_7d.hex_d2.Thm_GlobalTheory_Chamber_cM_expFam_shift_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Chamber
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : FamilySmooth → ∀ (k : ℕ) (𝔞 : Submodule ℝ (A0 k)), IsLevi 𝔞 → ∀ Q ∈ parF 𝔞 ∅, ∀ X Y : Finset (SV k) → A0 k, IsOrth 𝔞 X → ∀ h : A0 k, (∀ P ∈ parP 𝔞 Q, Y P = X P + pr P h) → cM 𝔞 Q (expFam Y) 0 = cM 𝔞 Q (expFam X) 0 := by
  first | exact @GlobalTheory.Chamber.cM_expFam_shift_zero | exact GlobalTheory.Chamber.cM_expFam_shift_zero | (intros; apply GlobalTheory.Chamber.cM_expFam_shift_zero <;> assumption)
end _root_.GlobalTheory.T
