-- Prove2me | Theorems.hex_2a.hex_59.Thm_SquareMaximality_Rectangle_Spectral_rectangleLaplacian_toMatrix_cosine
-- name    : SquareMaximality.Rectangle.Spectral.rectangleLaplacian_toMatrix_cosine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:31:40.27084+00:00
-- url     : https://prove2.me/theorems/2a596973-e300-58ad-bf9a-1cf95dc14c5d
-- title:
--   Spectral: rectangle Laplacian to Matrix cosine
-- statement:
--   In the tensor cosine basis, the rectangular Laplacian is diagonal.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Spectral.lean#L413-L430
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Spectral.lean#L413-L430

import Definitions.hex_6e.hex_f1.Def_SquareMaximality_Rectangle_ProductInputs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Spectral
open SimpleGraph
open Product
open Module
open scoped Matrix TensorProduct
noncomputable section
attribute [local instance] SquareMaximality.Rectangle.Spectral.pathAdjDecidable
attribute [local instance] SquareMaximality.Rectangle.Spectral.rectangleAdjDecidable

theorem SquareMaximality.Rectangle.Spectral.rectangleLaplacian_toMatrix_cosine {a t : ℕ} (ha : 0 < a) (ht : 0 < t) :
    LinearMap.toMatrix (rectangleCosineBasis a t ha ht)
        (rectangleCosineBasis a t ha ht)
        (Matrix.toLin' ((pathGraph a □ pathGraph t).lapMatrix ℝ)) =
      Matrix.diagonal (fun jk : Fin a × Fin t => eigenvalue a t jk.1 jk.2) := by sorry
