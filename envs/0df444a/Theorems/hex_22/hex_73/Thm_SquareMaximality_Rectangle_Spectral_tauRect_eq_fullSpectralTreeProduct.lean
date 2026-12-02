-- Prove2me | Theorems.hex_22.hex_73.Thm_SquareMaximality_Rectangle_Spectral_tauRect_eq_fullSpectralTreeProduct
-- name    : SquareMaximality.Rectangle.Spectral.tauRect_eq_fullSpectralTreeProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:31:40.107104+00:00
-- url     : https://prove2.me/theorems/2273cb98-711f-509c-87b8-b5e0ee717171
-- title:
--   Spectral: tau Rect eq full Spectral Tree Product
-- statement:
--   The Matrix--Tree cofactor, combined with the explicit cosine
--   diagonalization above, is the normalized product of the nonzero rectangular
--   Laplacian eigenvalues.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Spectral.lean#L659-L690
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Spectral.lean#L659-L690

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

theorem SquareMaximality.Rectangle.Spectral.tauRect_eq_fullSpectralTreeProduct
    (hMatrixTree : RectangleCofactorInput) {a t : ℕ}
    (ha : 0 < a) (ht : 0 < t) :
    (tauRect a t : ℝ) = fullSpectralTreeProduct a t := by sorry
