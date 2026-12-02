-- Prove2me | solution 1 for UnitaryProducts.Prose.walkLogIntegral_contDiffOn_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:40:39.283411+00:00
-- url     : https://prove2.me/submissions/5838b637-7007-489c-9370-07190078cd48

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Theorems.hex_d1.hex_c8.Thm_UnitaryProducts_Prose_continuousOn_integral_rectangle
public import Theorems.hex_1e.hex_1c.Thm_UnitaryProducts_Prose_contDiffOn_two_of_integral_derivatives
public import Theorems.hex_24.hex_2c.Thm_UnitaryProducts_Prose_continuousOn_walkLogSecondIntegrand
public import Theorems.hex_5a.hex_1c.Thm_UnitaryProducts_hasDerivAt_walkLogDerivativeIntegral
public import Theorems.hex_81.hex_25.Thm_UnitaryProducts_hasDerivAt_walkLogIntegral


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator Pointwise
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {V D E : ℝ → 𝕄} {a b : ℝ}
    (hab : a < b) (hV : ContinuousOn V (Icc a b))
    (hD : ContinuousOn D (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt V (D s) s)
    (hdd : ∀ s ∈ Ioo a b, HasDerivAt D (E s) s)
    (hu : ∀ s ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1, IsUnit (1 + u • (V s - 1)))
    (hZ : ContinuousOn (fun p : ℝ × ℝ ↦ walkLogResolvent (V p.1) p.2)
      (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hFint : ContinuousOn (fun p : ℝ × ℝ ↦ (V p.1 - 1) * walkLogResolvent (V p.1) p.2)
      (Icc a b ×ˢ Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 2 (fun s ↦ walkLogIntegral (V s)) (Icc a b) ∧
      ContinuousOn (fun s ↦ walkLogSecondIntegral (V s) (D s) (E s)) (Icc a b) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt (fun t ↦ walkLogIntegral (V t))
        (walkLogFirstIntegral (V s) (D s)) (Icc a b) s) ∧
      (∀ s ∈ Icc a b, HasDerivWithinAt (fun t ↦ walkLogFirstIntegral (V t) (D t))
        (walkLogSecondIntegral (V s) (D s) (E s)) (Icc a b) s) := by
  have hd' : ContinuousOn (fun p : ℝ × ℝ ↦ D p.1) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    hD.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
  have hF := continuousOn_integral_rectangle
    (F := fun s u ↦ (V s - 1) * walkLogResolvent (V s) u)
    hFint
  have hG := continuousOn_integral_rectangle
    (F := fun s u ↦ walkLogResolvent (V s) u * D s * walkLogResolvent (V s) u)
    ((hZ.mul hd').mul hZ)
  have hH := continuousOn_integral_rectangle
    (F := fun s u ↦ walkLogResolvent (V s) u * E s * walkLogResolvent (V s) u -
      (2 * u) • (walkLogResolvent (V s) u * D s * walkLogResolvent (V s) u *
        D s * walkLogResolvent (V s) u))
    (continuousOn_walkLogSecondIntegrand hV hD hE hu)
  obtain ⟨hc, hdw, hddw⟩ := contDiffOn_two_of_integral_derivatives hab hF hG hH
    (fun s hs ↦ hasDerivAt_walkLogIntegral hs hV hD hd hu)
    (fun s hs ↦ hasDerivAt_walkLogDerivativeIntegral hs hV hD hE hd hdd hu)
  exact ⟨hc, hH, hdw, hddw⟩
end UnitaryProducts.Prose
