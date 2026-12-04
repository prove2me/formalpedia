-- Prove2me | Theorems.hex_1f.hex_73.Thm_GlobalTheory_Chamber_SumSplit_sum_isOrth
-- name    : GlobalTheory.Chamber.SumSplit.sum_isOrth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:42:44.282552+00:00
-- url     : https://prove2.me/theorems/1f732cca-d4ef-52bc-9ae4-9e217f41bb38
-- title:
--   Sum Split: sum is Orth
-- statement:
--   The Sum Split construction uses the sum is Orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChamberCoefficientProductFormula.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChamberCoefficientProductFormula.lean#L17-L22

import Mathlib
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChamberCoefficientProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Chamber
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.SumSplit

theorem GlobalTheory.Chamber.SumSplit.sum_isOrth {k : ℕ} {𝔞 : Submodule ℝ (A0 k)} {X Y W : Finset (SV k) → A0 k} (hX : IsOrth 𝔞 X)
    (hY : IsOrth 𝔞 Y) (hW : ∀ P ∈ parF 𝔞 ∅, W P = X P + Y P) : IsOrth 𝔞 W := by sorry
