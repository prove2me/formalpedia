-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.LemmaJ.window_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:45:32.663271+00:00
-- url     : https://prove2.me/submissions/1e7f28a6-9c62-4d25-8924-4a79b2b3ebed

import Definitions.hex_58.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LemmaJ
import Definitions.hex_84.hex_25.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpUnif

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.LemmaJ
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Pv.LemmaJ
theorem _root_.solution {b θ' C1 Ca m : ℝ} (hb : 1 ≤ b) (hθ : b ^ (-(C1 * m ^ 2)) ≤ θ') (hCa : 2 * C1 ≤ Ca) :
    θ' ^ (-(2 : ℤ)) ≤ 1 * b ^ (Ca * m ^ 2) := by
  have hb0 : 0 < b := by linarith
  have hp : 0 < b ^ (-(C1 * m ^ 2)) := Real.rpow_pos_of_pos hb0 _
  have hθ0 : 0 < θ' := lt_of_lt_of_le hp hθ
  rw [one_mul, zpow_neg, zpow_two]
  have hsq : b ^ (-(C1 * m ^ 2)) * b ^ (-(C1 * m ^ 2)) ≤ θ' * θ' := mul_le_mul hθ hθ hp.le hθ0.le
  have hinv : (θ' * θ')⁻¹ ≤ (b ^ (-(C1 * m ^ 2)) * b ^ (-(C1 * m ^ 2)))⁻¹ :=
    inv_anti₀ (mul_pos hp hp) hsq
  have heq : (b ^ (-(C1 * m ^ 2)) * b ^ (-(C1 * m ^ 2)))⁻¹ = b ^ (2 * C1 * m ^ 2) := by
    rw [← Real.rpow_add hb0, ← Real.rpow_neg hb0.le]
    ring_nf
  have hmono : b ^ (2 * C1 * m ^ 2) ≤ b ^ (Ca * m ^ 2) := by
    apply Real.rpow_le_rpow_of_exponent_le hb
    have : 0 ≤ m ^ 2 := sq_nonneg m
    nlinarith
  linarith
end Formalism.MainNotions.S.Pv.LemmaJ
