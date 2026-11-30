-- Prove2me | Theorems.hex_1e.hex_4b.Thm_GlobalTheory_Honda_HeightTwo_norm_coeff_pow_le
-- name    : GlobalTheory.Honda.HeightTwo.norm_coeff_pow_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:26:31.510081+00:00
-- url     : https://prove2.me/theorems/1e4b4412-9881-4b8c-a9d7-15c4cd2078c2
-- title:
--   Height Two: norm coeff pow le
-- statement:
--   The Height Two construction uses the norm coeff pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeightTwoHondaTypeFirstCoeffNormEqOne.lean#L61-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeightTwoHondaTypeFirstCoeffNormEqOne.lean#L61-L75

import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeightTwoHondaTypeFirstCoeffNormEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
noncomputable section
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.HeightTwo
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.Honda.HeightTwo.norm_coeff_pow_le (g : K⟦X⟧) (r : ℝ) (m : ℕ) (hr : 0 ≤ r) (hg : ∀ j ≤ m, ‖coeff j g‖ ≤ r) :
    ∀ k j, j ≤ m → ‖coeff j (g ^ k)‖ ≤ r ^ k := by sorry
