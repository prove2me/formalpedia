-- Prove2me | solution 1 for SquareMaximality.GramCauchyBinet.det_principal_gram_eq_sq_maximalMinor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:32:27.943849+00:00
-- url     : https://prove2.me/submissions/7e34776c-bde1-44e2-a59c-9344e43ea821

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_34.hex_44.Def_SquareMaximality_LinearAlgebra_GramCauchyBinet
import Theorems.hex_58.hex_fe.Thm_SquareMaximality_GramCauchyBinet_det_principal_gram_eq_sq_minor

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.GramCauchyBinet
open scoped BigOperators Matrix Polynomial
variable {R I E : Type*} [CommRing R]
namespace SquareMaximality.GramCauchyBinet
theorem _root_.solution
    [Fintype I] [Fintype E] [DecidableEq E]
    (B : Matrix I E R) (s : Finset E)
    (hs : s.card = Fintype.card I) :
    Matrix.det ((Bᵀ * B).submatrix
      (Subtype.val : s → E) (Subtype.val : s → E)) =
      maximalMinor B s ^ 2 := by
  have hcard : Fintype.card s = Fintype.card I := by
    simpa using hs
  rw [maximalMinor, dif_pos hcard]
  exact det_principal_gram_eq_sq_minor B s (Fintype.equivOfCardEq hcard)
end SquareMaximality.GramCauchyBinet
