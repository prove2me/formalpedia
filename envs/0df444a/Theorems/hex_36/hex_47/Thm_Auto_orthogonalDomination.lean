-- Prove2me | Theorems.hex_36.hex_47.Thm_Auto_orthogonalDomination
-- name    : Auto.orthogonalDomination
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:41.488263+00:00
-- url     : https://prove2.me/theorems/36475bc7-a312-485f-b080-f19dfe055adf
-- title:
--   Auto: orthogonal Domination
-- statement:
--   **Proposition.**
--
--   Let     $\alpha_0 ,\alpha_1\in\mathbb{R}^2$ be linearly independent unit vectors.
--   Then for every $x\in \mathbb{R}^2$ we have
--
--   $$
--        |x\cdot \alpha_0^\perp|\le  2|\alpha_0\cdot \alpha_1^\perp|^{-1}| x\cdot \alpha_1|
--   $$
--
--   or
--
--   $$
--        | x\cdot \alpha_1^\perp|\le   2| \alpha_0\cdot \alpha_1^\perp|^{-1}|x\cdot \alpha_0|
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7244-L7272
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7244-L7272

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.orthogonalDomination
    (α₀ α₁ x : EuclideanSpace ℝ (Fin 2))
    (hα₀ : ‖α₀‖ = 1) (hα₁ : ‖α₁‖ = 1)
    (hlin : LinearIndependent ℝ ![α₀, α₁]) :
    |inner ℝ x ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₀)| ≤
        2 * |inner ℝ α₀
          ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁)|⁻¹ *
          |inner ℝ x α₁| ∨
      |inner ℝ x ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁)| ≤
        2 * |inner ℝ α₀
          ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁)|⁻¹ *
          |inner ℝ x α₀| := by sorry
