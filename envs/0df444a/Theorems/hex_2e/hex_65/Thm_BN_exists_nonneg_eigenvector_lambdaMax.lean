-- Prove2me | Theorems.hex_2e.hex_65.Thm_BN_exists_nonneg_eigenvector_lambdaMax
-- name    : BN.exists_nonneg_eigenvector_lambdaMax
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:52:50.397443+00:00
-- url     : https://prove2.me/theorems/2e65f34a-49fd-5cd8-b6b1-2e35a98ce9ae
-- title:
--   BN: exists nonneg eigenvector lambda Max
-- statement:
--   **SP03.** A symmetric entrywise-nonnegative matrix has a nonnegative unit eigenvector
--   for `lambdaMax`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Perron.lean#L101-L162
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Perron.lean#L101-L162

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
set_option autoImplicit true
open BN
open Matrix Module.End Metric WithLp
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}

theorem BN.exists_nonneg_eigenvector_lambdaMax (hB : B.IsHermitian)
    (hnn : ∀ i j, 0 ≤ B i j) [Nonempty n] :
    ∃ u : n → ℝ, (∀ i, 0 ≤ u i) ∧ ∑ i, u i ^ 2 = 1 ∧ B *ᵥ u = lambdaMax hB • u := by sorry
