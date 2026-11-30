-- Prove2me | Theorems.hex_12.hex_24.Thm_QuantumParallelRepetition_dSVDensityRationalCanonicalPrefixMask_eq_diagonal
-- name    : QuantumParallelRepetition.dSVDensityRationalCanonicalPrefixMask_eq_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:44.608116+00:00
-- url     : https://prove2.me/theorems/1224312a-175d-4bf6-aaed-072e95e5338a
-- title:
--   QuantumParallelRepetition.dSVDensityRationalCanonicalPrefixMask_eq_diagonal
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | QuantumParallelRepetition | external Lean 4.33.1 validation; bundle SHA256 d8765170d1380c2591d50d87f9ea8fe3c5625537d968525072fc32b227592634

import Mathlib
import Definitions.hex_17.hex_05.Def_QuantumParallelRepetition
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
open QuantumParallelRepetition
open scoped ComplexOrder Matrix BigOperators InnerProductSpace
open Complex Matrix Finset
noncomputable section
open WithLp
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

theorem QuantumParallelRepetition.dSVDensityRationalCanonicalPrefixMask_eq_diagonal
    {d : ℕ} (w : ℝ) (N : ℕ)
    (ξ : BipartiteUnitVector d) :
    dSVDensityRationalCanonicalPrefixMask w N ξ =
      Matrix.diagonal
        (fun q : DSVUniformDensityThresholdLocalIndex N d =>
          if dSVDensityRationalProjectiveThresholdBin w N q.1
              ((dSVSoftBobLeftReducedDensity_posSemidef
                ξ).isHermitian.eigenvalues q.2) = true
          then (1 : ℂ) else 0) := by sorry
