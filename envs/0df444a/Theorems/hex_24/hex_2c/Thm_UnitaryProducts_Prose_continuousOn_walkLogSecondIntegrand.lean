-- Prove2me | Theorems.hex_24.hex_2c.Thm_UnitaryProducts_Prose_continuousOn_walkLogSecondIntegrand
-- name    : UnitaryProducts.Prose.continuousOn_walkLogSecondIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:32:16.048624+00:00
-- url     : https://prove2.me/theorems/242c0118-8216-5774-b091-f9559b3c23b7
-- title:
--   Prose: continuous On walk Log Second Integrand
-- statement:
--   Lemma A.2(ii): the second differentiated integrand is jointly continuous on
--   the entire parameter rectangle, including its boundary.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean#L211-L226
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean#L211-L226

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator Pointwise
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem UnitaryProducts.Prose.continuousOn_walkLogSecondIntegrand {V D E : ℝ → A} {S : Set ℝ}
    (hV : ContinuousOn V S) (hD : ContinuousOn D S) (hE : ContinuousOn E S)
    (hu : ∀ s ∈ S, ∀ u ∈ Icc (0 : ℝ) 1, IsUnit (1 + u • (V s - 1))) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      walkLogResolvent (V p.1) p.2 * E p.1 * walkLogResolvent (V p.1) p.2 -
        (2 * p.2) • (walkLogResolvent (V p.1) p.2 * D p.1 *
          walkLogResolvent (V p.1) p.2 * D p.1 * walkLogResolvent (V p.1) p.2))
      (S ×ˢ Icc (0 : ℝ) 1) := by sorry
