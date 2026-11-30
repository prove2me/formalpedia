-- Prove2me | Theorems.hex_27.hex_14.Thm_EllipsoidGLS_Rounded_volume_ellipsoid_congr
-- name    : EllipsoidGLS.Rounded.volume_ellipsoid_congr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:02:29.101481+00:00
-- url     : https://prove2.me/theorems/27143c5d-a69f-56ae-8de7-822b534db6cf
-- title:
--   Volume of an ellipsoid under a congruence $A\mapsto MAM^{\mathsf T}$
-- statement:
--   Let $A$ be a symmetric positive definite $n\times n$ real matrix, let $M$ be an invertible $n\times n$ real matrix, and let $z,z'\in\mathbb R^n$. Write $E(z,A)=\{x : (x-z)^{\mathsf T}A^{-1}(x-z)\le1\}$ and let $\mu$ be Lebesgue measure on $\mathbb R^n$. Then
--
--   $$\mu\bigl(E(z',MAM^{\mathsf T})\bigr)=|\det M|\,\mu\bigl(E(z,A)\bigr).$$
--
--   Indeed $E(z',MAM^{\mathsf T})$ is the image of $E(z,A)$ under the affine map $x\mapsto M(x-z)+z'$. This is the reduction used in the proof of Lemma (2.2): the volume of an ellipsoid obtained from $E_k$ by an update of the form $A\mapsto MAM^{\mathsf T}$ is computed by the determinant of $M$.
--
--   **Formalization Note** $\mathbb R^n$ is `Fin n → ℝ` with `MeasureTheory.volume`; the ellipsoid is `LinearOptimization.ellipsoid`, and the factor is `ENNReal.ofReal |M.det|`.
-- source:
--   Grötschel–Lovász–Schrijver, Combinatorica 1 (1981) 169–197, https://doi.org/10.1007/bf02579273, proof of Lemma (2.2), p. 175 ("the volume of E_k^* can be calculated from the volume of E_k; ... it suffices to consider the case A_k = I").

import Mathlib
import Definitions.hex_a5.hex_93.Def_LinearOptimization_Ellipsoid
import Definitions.hex_6e.hex_ae.Def_EllipsoidGLS_Rounded_Basic
import Definitions.hex_7d.hex_cd.Def_EllipsoidGLS_Rounded_Run

namespace EllipsoidGLS.Rounded

open Matrix

theorem volume_ellipsoid_congr {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (hM : M.det ≠ 0) (z z' : Fin n → ℝ) :
    MeasureTheory.volume (LinearOptimization.ellipsoid z' (M * A * Mᵀ)) =
      ENNReal.ofReal |M.det| * MeasureTheory.volume (LinearOptimization.ellipsoid z A) := by sorry

end EllipsoidGLS.Rounded
