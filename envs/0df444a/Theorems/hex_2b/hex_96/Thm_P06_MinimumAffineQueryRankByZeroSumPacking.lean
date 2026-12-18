-- Prove2me | Theorems.hex_2b.hex_96.Thm_P06_MinimumAffineQueryRankByZeroSumPacking
-- name    : P06_MinimumAffineQueryRankByZeroSumPacking
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T10:22:44.417696+00:00
-- url     : https://prove2.me/theorems/2b96301a-6731-54b1-b8be-be25656f4684
-- title:
--   Minimum homogeneous unary/binary query rank from zero-sum packing
-- statement:
--   For a finite matrix A over F₂, define Z(A) as the largest number of pairwise disjoint nonempty coordinate supports whose columns sum to zero. Define the residual query rank as the minimum codimension, inside ker(A), of an actual homogeneous unary/binary parity-system solution subspace contained in ker(A); unary queries pin coordinates to zero and binary queries require endpoint values to be equal. The minimum is n − rank(A) − Z(A). This package states the homogeneous core formula. It makes no machine-complexity or efficient-optimization claim and does not include the affine translation/quotient-coordinate wrapper in this public theorem contract.
-- source:
--   P06 research archive, execute-affine-rank.json; homogeneous unary/binary query-rank core of the affine characterization by disjoint zero-sum column supports.

import Definitions.hex_b1.hex_2f.Def_P06_AffineQueryRankModel

theorem P06_MinimumAffineQueryRankByZeroSumPacking {n m : ℕ}
    (A : Fin n → Fin m → ZMod 2) :
    AffineRank.minimumResidualQueryRank A =
      n - Module.finrank (ZMod 2)
          (LinearMap.range (AffineRank.matrixActionLinearMap A)) -
        AffineRank.zeroSumPackingNumber A := by sorry
