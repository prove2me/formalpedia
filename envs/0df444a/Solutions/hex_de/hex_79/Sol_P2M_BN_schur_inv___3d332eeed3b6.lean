-- Prove2me | solution 1 for P2M_BN_schur_inv___3d332eeed3b6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:30:03.464196+00:00
-- url     : https://prove2.me/submissions/d60069e0-baee-469d-89d3-3ba7e716cde9

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_83.hex_9f.Thm_P2M_BN_leading2_mul_schur_inv___0b6494ca72f5

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (hq : ∀ i, 0 < q i) (i j : Fin 2) :
    (𝒜 t q)⁻¹ i.castSucc j.castSucc -
        (𝒜 t q)⁻¹ i.castSucc 2 * (𝒜 t q)⁻¹ 2 j.castSucc / (𝒜 t q)⁻¹ 2 2 =
      ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ i j := by
  have hPS := leading2_mul_schur_inv_𝒜 t q hq
  rw [inv_eq_right_inv hPS, of_apply]
end BN
