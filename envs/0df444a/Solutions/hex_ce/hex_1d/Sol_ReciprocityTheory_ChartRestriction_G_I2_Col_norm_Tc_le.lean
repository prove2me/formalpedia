-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.norm_Tc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:05:10.683301+00:00
-- url     : https://prove2.me/submissions/9633ea02-658f-4a17-b64d-14833e24a6a2

import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Definitions.hex_cc.hex_04.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAC
import Definitions.hex_f6.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_DifferentiableZeroModeLiftOf
import Theorems.hex_9e.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_norm_Tm
import Theorems.hex_d2.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uQ_out
import Theorems.hex_15.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uc_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (q : ℕ) (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ)
include hI
variable {q β}
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t, ‖β t‖ ^ 2 * Real.exp (-(q * Real.pi) * ‖t‖ ^ 2) ≤ B ^ 2) (c : Qc X I) (v : Vsp X.dim) :
    ‖Tc X I q β c v‖ ≤ B * Real.exp (q * Real.pi * ‖v‖ ^ 2 / 2) *
      Real.exp (-(q * Real.pi) * ‖uc (IR I) v - uQ X I c‖ ^ 2) := by
  rw [Tc, norm_Tm hI, uc_sub, ← uQ_out]
  have hN : ‖β (wmap (IR I) (v - ((Quotient.out c : X.L) : Vsp X.dim)))‖ *
      Real.exp (-(q * Real.pi) * ‖wmap (IR I) (v - ((Quotient.out c : X.L) : Vsp X.dim))‖ ^ 2 / 2) ≤ B := by
    set t := wmap (IR I) (v - ((Quotient.out c : X.L) : Vsp X.dim))
    have h := hB t
    have hsq : (‖β t‖ * Real.exp (-(q * Real.pi) * ‖t‖ ^ 2 / 2)) ^ 2 =
        ‖β t‖ ^ 2 * Real.exp (-(q * Real.pi) * ‖t‖ ^ 2) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [← hsq] at h
    exact (pow_le_pow_iff_left₀ (by positivity) hB0 two_ne_zero).1 h
  calc _ ≤ Real.exp (q * Real.pi * ‖v‖ ^ 2 / 2) * Real.exp (-(q * Real.pi) * ‖uc (IR I) v - uQ X I c‖ ^ 2) * B :=
        mul_le_mul_of_nonneg_left hN (by positivity)
    _ = _ := by ring
end ReciprocityTheory.ChartRestriction.G.I2.Col
