-- Prove2me | Theorems.hex_14.hex_c3.Thm_SquareMaximality_GramCauchyBinet_det_gram_eq_sum_sq_maximalMinors
-- name    : SquareMaximality.GramCauchyBinet.det_gram_eq_sum_sq_maximalMinors
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:32:08.658368+00:00
-- url     : https://prove2.me/theorems/14c37303-69af-50da-83e8-6ae8e73dd821
-- title:
--   Gram Cauchy Binet: det gram eq sum sq maximal Minors
-- statement:
--   Cauchy--Binet for a Gram matrix: its determinant is the sum of the
--   squares of all maximal minors.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/LinearAlgebra/GramCauchyBinet.lean#L111-L121
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/LinearAlgebra/GramCauchyBinet.lean#L111-L121

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_34.hex_44.Def_SquareMaximality_LinearAlgebra_GramCauchyBinet
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.GramCauchyBinet
open scoped BigOperators Matrix Polynomial
variable {R I E : Type*} [CommRing R]

theorem SquareMaximality.GramCauchyBinet.det_gram_eq_sum_sq_maximalMinors
    [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    (B : Matrix I E R) :
    Matrix.det (B * Bᵀ) =
      ∑ s ∈ Finset.univ.powersetCard (Fintype.card I),
        maximalMinor B s ^ 2 := by sorry
