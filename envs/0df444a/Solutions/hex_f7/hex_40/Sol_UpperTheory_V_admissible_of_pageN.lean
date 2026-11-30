-- Prove2me | solution 1 for UpperTheory.V.admissible_of_pageN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:56:13.223455+00:00
-- url     : https://prove2.me/submissions/e54727c7-2301-4882-9534-2ebe403c10d6

import Definitions.hex_a9.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimeSetBoundDataOfPrimitiveChar
import Definitions.hex_7a.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_logpair
import Definitions.hex_16.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_bigpair
import Definitions.hex_8a.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_LogConductorMulHeightLeOfPageN
import Definitions.hex_e3.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_minusle
import Definitions.hex_fb.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_ErrorTermsLeSqrtExpRpow
import Definitions.hex_0e.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_ConductorBoundsOfIsChiField
import Definitions.hex_29.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_IsCMFieldOfIsChiField
import Definitions.hex_f4.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_AdmissibleOfPageN
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open UpperTheory UpperTheory.V
open Formalism.HC UpperTheory.Top
namespace UpperTheory.V
theorem _root_.solution {eps Ct : ℝ} (h0 : 0 < eps) (h1 : eps < 1 / 52) (hC : 1 ≤ Ct) {e : ℝ → ℕ}
    (he : ∀ x ≥ (1 : ℝ), PageN eps x (e x)) : admitted 4 Ct e fun x => ⌊x ^ Ct⌋₊ := by
  intro x hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  obtain ⟨a, b⟩ := he x hx1
  have h2 : x ^ (2 : ℝ) ≤ x ^ (2 + 8 * eps) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h3 : x ^ (2 + 8 * eps) ≤ x ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h4 : x ^ (4 : ℝ) = x * x ^ (3 : ℝ) := by
    rw [show (4 : ℝ) = 1 + 3 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
  have h5 : (0 : ℝ) ≤ x ^ (3 : ℝ) := by positivity
  have h6 : x ≤ x ^ Ct := Real.self_le_rpow_of_one_le hx1 hC
  have h8 : 2 * x ^ (3 : ℝ) ≤ x * x ^ (3 : ℝ) := mul_le_mul_of_nonneg_right hx h5
  refine ⟨?_, b.trans ((mul_le_mul_of_nonneg_left h3 zero_le_two).trans (h8.trans h4.ge)), Nat.le_floor (by push_cast; linarith), Nat.floor_le (by linarith)⟩
  rw [Real.rpow_two] at h2
  have h7 : (2 : ℝ) ^ 2 ≤ 2 ^ e x := by nlinarith
  exact (pow_le_pow_iff_right₀ (by norm_num)).1 h7
end UpperTheory.V
