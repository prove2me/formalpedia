-- Prove2me | Theorems.hex_29.hex_e5.Thm_GlobalTheory_JSW_secMat_main
-- name    : GlobalTheory.JSW.secMat_main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:10:14.088112+00:00
-- url     : https://prove2.me/theorems/29e585bb-ab78-54ae-b53d-2c404ffdc0e0
-- title:
--   JSW: sec Mat main
-- statement:
--   The JSW construction uses the sec Mat main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecMatEqAdd.lean#L84-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecMatEqAdd.lean#L84-L141

import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
import Definitions.hex_62.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroupStatement
import Definitions.hex_05.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecMatEqAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.JSW
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW
variable {n : ℕ}
open scoped Matrix

theorem GlobalTheory.JSW.secMat_main : ∀ (n : ℕ) (ρ j : Fin n), j ≤ ρ → (∀ v : Fin n → ℂ, v j ≠ 0 → IsUnit (Matrix.of (secMat ρ j v))) ∧ (∀ g ∈ levSet n (ρ + 1), rowCut ρ (g : Matrix (Fin n) (Fin n) ℂ) j ≠ 0 → g * (toGL (Matrix.of (secMat ρ j (rowCut ρ (g : Matrix (Fin n) (Fin n) ℂ)))))⁻¹ ∈ levSet n ρ) ∧ ∃ L : (Fin n → ℂ) →L[ℝ] (Fin n → Fin n → ℂ), ∀ v, secMat ρ j v = secMat ρ j 0 + L v := by sorry
