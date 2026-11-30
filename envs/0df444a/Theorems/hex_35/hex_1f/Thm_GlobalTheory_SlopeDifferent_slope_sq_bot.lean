-- Prove2me | Theorems.hex_35.hex_1f.Thm_GlobalTheory_SlopeDifferent_slope_sq_bot
-- name    : GlobalTheory.SlopeDifferent.slope_sq_bot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:02:58.001159+00:00
-- url     : https://prove2.me/theorems/351f047d-0419-5208-8a58-cae937f87243
-- title:
--   Slope Different: slope sq bot
-- statement:
--   The Slope Different construction uses the slope sq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeSqSubLeOfDifferentSmul.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeSqSubLeOfDifferentSmul.lean#L23-L29

import Mathlib
import Definitions.hex_ea.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeOfGaloisStable
import Definitions.hex_32.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeOfDifferentSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module TensorProduct Matrix GlobalTheory.SlopeExt GlobalTheory.SlopeGalois
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SlopeDifferent

theorem GlobalTheory.SlopeDifferent.slope_sq_bot {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {N : (K →+* ℂ) → V → ℝ} (hN : HasGram N) :
    slope_sq N (⊥ : Submodule (𝓞 K) V) = -Real.log 2 + Real.log |(discr K : ℝ)| / (Module.finrank ℚ K : ℝ) := by sorry
