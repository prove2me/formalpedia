-- Prove2me | solution 1 for GroundTheory.LocalField.localLFactor_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:16:04.897332+00:00
-- url     : https://prove2.me/submissions/41af1e74-a2d8-4a23-9284-dd3652c2c53b

import Definitions.hex_f5.hex_28.Def_GroundTheory_LocalFields_LocalZetaChar
import Definitions.hex_f8.hex_e2.Def_GroundTheory_LocalFields_LocalZetaIntegral
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Measure Topology Filter
open scoped WithZero NNReal ENNReal Pointwise

section
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (χ : Kˣ →* ℂˣ)

theorem aux_q : (1:ℝ) < (residueCard K : ℝ) := by
  have : 1 < residueCard K := by
    unfold GroundTheory.LocalField.residueCard
    exact Finite.one_lt_card
  exact_mod_cast this

theorem aux_norm : ‖((χ (unifUnit K) : ℂˣ) : ℂ)‖ = (residueCard K : ℝ) ^ (-quasiCharExponent χ) := by
  unfold GroundTheory.LocalField.quasiCharExponent
  rw [neg_neg]
  have h1 := aux_q (K := K)
  rw [Real.rpow_logb (zero_lt_one.trans h1) h1.ne' (norm_pos_iff.mpr (χ (unifUnit K)).ne_zero)]

theorem aux_lt {s : ℂ} (hs : -quasiCharExponent χ < s.re) :
    ‖((χ (unifUnit K) : ℂˣ) : ℂ) * (residueCard K : ℂ) ^ (-s)‖ < 1 := by
  have h1 := aux_q (K := K)
  have q0 : (0:ℝ) < (residueCard K : ℝ) := zero_lt_one.trans h1
  have hn : ‖(residueCard K : ℂ) ^ (-s)‖ = (residueCard K : ℝ) ^ (-s.re) := by
    have : ((residueCard K : ℂ)) = (((residueCard K : ℝ)) : ℂ) := by norm_cast
    rw [this, Complex.norm_cpow_eq_rpow_re_of_pos q0, Complex.neg_re]
  rw [norm_mul, aux_norm, hn, ← Real.rpow_add q0]
  refine Real.rpow_lt_one_of_one_lt_of_neg h1 ?_
  linarith

theorem aux_ne {s : ℂ} (hs : -quasiCharExponent χ < s.re) :
    1 - ((χ (unifUnit K) : ℂˣ) : ℂ) * (residueCard K : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have := aux_lt χ hs
  rw [← sub_eq_zero.mp h, norm_one] at this
  exact lt_irrefl _ this
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Measure Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (χ : Kˣ →* ℂˣ)
variable {χ}
variable (hχ : Continuous χ)
include hχ
theorem _root_.solution {s : ℂ} (hs : -quasiCharExponent χ < s.re) :
    localLFactor χ s ≠ 0  := by
  unfold GroundTheory.LocalField.localLFactor
  split_ifs
  · exact inv_ne_zero (aux_ne χ hs)
  · exact one_ne_zero

