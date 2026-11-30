-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.DII_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:18:13.679161+00:00
-- url     : https://prove2.me/submissions/4a4e3a9b-8ed0-47cb-b033-c8a294cda93b

import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_c1.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_NotInert
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions Formalism.MainNotions.AuxBlock8
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (x DII Np N1 r k lb n' c c0 b' : ℝ) (hx : 500 ≤ x) (hDII0 : 0 ≤ DII) (hNp0 : 0 ≤ Np) (hN10 : 0 ≤ N1)
    (hr0 : 0 ≤ r) (hk0 : 0 ≤ k) (hlb0 : 0 ≤ lb) (hn0 : 0 ≤ n') (hc0 : 0 ≤ c) (hc00 : 0 ≤ c0)
    (hDII : 480 * DII ≤ x) (hNp : Np ≤ 40 * x ^ 3) (hN1 : N1 ≤ x) (hr : r ≤ x) (hk : k ≤ x ^ 6) (hlb : lb ≤ 4 * x)
    (hn : n' ≤ x ^ 3) (hc : c ≤ b') (hc0' : c0 ≤ 5 * b') (hb : 1 ≤ b') :
    DII * Np * (N1 ^ 3 + r ^ 5 + k ^ 2) * lb + 2 * r * n' * c + r * Np * c0 + 1 ≤ x ^ 18 * b' := by

  have hx0 : (0:ℝ) ≤ x := by linarith
  have hx1 : (1:ℝ) ≤ x := by linarith
  have hS : N1 ^ 3 + r ^ 5 + k ^ 2 ≤ 3 * x ^ 12 := by
    have a1 : N1 ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hN10 hN1 3
    have a2 : r ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ hr0 hr 5
    have a3 : k ^ 2 ≤ (x ^ 6) ^ 2 := pow_le_pow_left₀ hk0 hk 2
    have e3 : x ^ 3 ≤ x ^ 12 := pow_le_pow_right₀ hx1 (by norm_num)
    have e5 : x ^ 5 ≤ x ^ 12 := pow_le_pow_right₀ hx1 (by norm_num)
    have e6 : (x ^ 6) ^ 2 = x ^ 12 := by ring
    linarith
  have hS0 : 0 ≤ N1 ^ 3 + r ^ 5 + k ^ 2 :=
    add_nonneg (add_nonneg (pow_nonneg hN10 3) (pow_nonneg hr0 5)) (sq_nonneg k)
  have hA0 : 0 ≤ x / 480 * (40 * x ^ 3) :=
    mul_nonneg (div_nonneg hx0 (by norm_num)) (mul_nonneg (by norm_num) (pow_nonneg hx0 3))
  have h1 : DII * Np ≤ x / 480 * (40 * x ^ 3) := mul_le_mul (by linarith) hNp hNp0 (by linarith)
  have h2 : DII * Np * (N1 ^ 3 + r ^ 5 + k ^ 2) ≤ x / 480 * (40 * x ^ 3) * (3 * x ^ 12) :=
    mul_le_mul h1 hS hS0 hA0
  have h3 : DII * Np * (N1 ^ 3 + r ^ 5 + k ^ 2) * lb ≤ x / 480 * (40 * x ^ 3) * (3 * x ^ 12) * (4 * x) :=
    mul_le_mul h2 hlb hlb0 (mul_nonneg hA0 (mul_nonneg (by norm_num) (pow_nonneg hx0 12)))
  have h4 : 2 * r * n' * c ≤ 2 * x * x ^ 3 * b' :=
    mul_le_mul (mul_le_mul (by linarith) hn hn0 (by linarith)) hc hc0
      (mul_nonneg (by linarith) (pow_nonneg hx0 3))
  have h5 : r * Np * c0 ≤ x * (40 * x ^ 3) * (5 * b') :=
    mul_le_mul (mul_le_mul hr hNp hNp0 hx0) hc0' hc00 (mul_nonneg hx0 (mul_nonneg (by norm_num) (pow_nonneg hx0 3)))
  have hx17 : x ^ 4 ≤ x ^ 17 := pow_le_pow_right₀ hx1 (by norm_num)
  have hx4 : 1 ≤ x ^ 4 := one_le_pow₀ hx1
  have hB : 500 * x ^ 17 ≤ x ^ 18 := by
    have : x ^ 18 = x * x ^ 17 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hx (pow_nonneg hx0 17)
  have hb0 : (0:ℝ) ≤ b' := by linarith
  have hC : 500 * x ^ 17 * b' ≤ x ^ 18 * b' := mul_le_mul_of_nonneg_right hB hb0
  have h6 : x ^ 17 ≤ x ^ 17 * b' := le_mul_of_one_le_right (pow_nonneg hx0 17) hb
  have h7 : x ^ 4 * b' ≤ x ^ 17 * b' := mul_le_mul_of_nonneg_right hx17 hb0
  have h8 : 1 ≤ x ^ 17 * b' := one_le_mul_of_one_le_of_one_le (le_trans hx4 hx17) hb
  linarith [h3, h4, h5, h6, h7, h8, hC]
end Formalism.MainNotions.G.Joints
