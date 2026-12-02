-- Prove2me | Theorems.hex_18.hex_8f.Thm_UnitaryProducts_Prose_exists_local_walkLogIntegral_contDiffOn
-- name    : UnitaryProducts.Prose.exists_local_walkLogIntegral_contDiffOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:32:25.562227+00:00
-- url     : https://prove2.me/theorems/188f4ce0-4390-5cbf-8eb9-638f1348989d
-- title:
--   Prose: exists local walk Log Integral cont Diff On
-- statement:
--   Lemma A.2(ii), the full local integral argument: near each `s₀`, the frozen
--   integral is `C²`, its derivatives are the differentiated integrals with continuous
--   second derivative, and it equals the prescribed logarithm. The closed relative
--   neighborhood includes one-sided neighborhoods at `0` and `1`. No smoothness or
--   continuity of the logarithm is assumed.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean#L325-L409
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean#L325-L409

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
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.exists_local_walkLogIntegral_contDiffOn {H W : ℝ → 𝕄} {a : ℝ → ℝ} {w : ℝ}
    (hw : w < 2 * π) (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hc : ContDiffOn ℝ 2 W (Icc (0 : ℝ) 1))
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, evol (H s) 1 = W s)
    (hwindow : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) i,
      (hH s hs).eigenvalues i ∈ Icc (a s) (a s + w))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∃ δ > 0,
      let K := Icc (max 0 (s₀ - δ)) (min 1 (s₀ + δ))
      let μ := a s₀ + w / 2
      let V := fun s ↦ Complex.exp (I * (μ : ℂ)) • W s
      let D := derivWithin V K
      let E := derivWithin D K
      let F := fun s ↦ (μ : ℂ) • (1 : 𝕄) + I • walkLogIntegral (V s)
      K ∈ 𝓝[Icc (0 : ℝ) 1] s₀ ∧ s₀ ∈ K ∧
      ContDiffOn ℝ 2 F K ∧ EqOn H F K ∧
      ContinuousOn (fun s ↦ I • walkLogSecondIntegral (V s) (D s) (E s)) K ∧
      (∀ s ∈ K, HasDerivWithinAt F (I • walkLogFirstIntegral (V s) (D s)) K s) ∧
      (∀ s ∈ K, HasDerivWithinAt (fun t ↦ I • walkLogFirstIntegral (V t) (D t))
        (I • walkLogSecondIntegral (V s) (D s) (E s)) K s) := by sorry
