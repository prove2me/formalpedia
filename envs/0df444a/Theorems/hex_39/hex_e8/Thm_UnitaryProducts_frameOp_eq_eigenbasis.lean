-- Prove2me | Theorems.hex_39.hex_e8.Thm_UnitaryProducts_frameOp_eq_eigenbasis
-- name    : UnitaryProducts.frameOp_eq_eigenbasis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:09:24.007436+00:00
-- url     : https://prove2.me/theorems/39e835d6-4828-5c12-80fc-3a4e7d6ed69a
-- title:
--   Unitary Products: frame Op eq eigenbasis
-- statement:
--   **The frame operator in an eigenbasis.**  For `h` Hermitian with eigenvalues in an interval
--   of length `w < 2π`, with `U` the unitary of eigenvectors and `λ` the eigenvalues,
--   `N_h(D) = U · [θ(λ_a − λ_b) (U† D U)_{ab}] · U†`: in the eigenbasis of `h` the frame operator
--   multiplies the `(a, b)` entry by `θ(λ_a − λ_b)`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameMultiplier.lean#L127-L178
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameMultiplier.lean#L127-L178

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts
open UnitaryProducts.Corrector Complex Matrix Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.frameOp_eq_eigenbasis {h : 𝕄} (hh : h.IsHermitian) {m w : ℝ}
    (hw : w < 2 * π) (hev : ∀ i, hh.eigenvalues i ∈ Icc m (m + w)) (D : 𝕄) :
    frameOp h D
      = (hh.eigenvectorUnitary : 𝕄)
          * Matrix.of (fun a b ↦ (frameMult (hh.eigenvalues a - hh.eigenvalues b) : ℂ)
              * (star (hh.eigenvectorUnitary : 𝕄) * D * hh.eigenvectorUnitary) a b)
          * star (hh.eigenvectorUnitary : 𝕄) := by sorry
