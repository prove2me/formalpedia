-- Prove2me | solution 1 for CVQKD.Discrete.scoreEffect_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:43.216607+00:00
-- url     : https://prove2.me/submissions/cbd98f1c-5bf2-4efb-b5d7-a0af9aaf25e0

import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_91.hex_72.Def_CVQKD_Discrete_CreationFactor
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_8c.hex_98.Def_CVQKD_Discrete_InverseRow
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Theorems.hex_0c.hex_c1.Thm_CVQKD_Discrete_tiltEffect_inner

noncomputable section

section
/-! The displaced single-mode inverse and the optimal comparison for a fixed
complex record. All label maps act on the extracted coefficients only. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

open ContinuousLinearMap

/-- Literal heterodyne matrix elements, including the zero tilt. -/
private theorem scoreEffect_inner {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (u v : Mode) : inner ℂ u (scoreEffect s h a y v) =
      ∫ x : ℂ, ((Real.exp (-s * opticalScore h a x y) / Real.pi : ℝ) : ℂ) *
        inner ℂ u (oneModeCoherent x) * inner ℂ (oneModeCoherent x) v := by
  rw [scoreEffect, tiltEffect_inner (score_valid hs hh a y)]
  apply integral_congr_ae
  filter_upwards with x
  rw [score_density s h a y x]
end CVQKD.Discrete
end

/-! The displaced single-mode inverse and the optimal comparison for a fixed
complex record. All label maps act on the extracted coefficients only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete
open ContinuousLinearMap

theorem solution {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ) (y : ℂ)
    (v : Mode) : (inner ℂ v (scoreEffect s h a y v)).re =
      ∫ x : ℂ, Real.exp (-s * opticalScore h a x y) / Real.pi *
        ‖inner ℂ (oneModeCoherent x) v‖ ^ 2 := by
  rw [scoreEffect_inner hs hh]
  have he (x : ℂ) : ((Real.exp (-s * opticalScore h a x y) / Real.pi : ℝ) : ℂ) *
      inner ℂ v (oneModeCoherent x) * inner ℂ (oneModeCoherent x) v =
      ((Real.exp (-s * opticalScore h a x y) / Real.pi *
        ‖inner ℂ (oneModeCoherent x) v‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, ← inner_conj_symm v (oneModeCoherent x), Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  simp_rw [he]
  rw [integral_complex_ofReal, Complex.ofReal_re]
