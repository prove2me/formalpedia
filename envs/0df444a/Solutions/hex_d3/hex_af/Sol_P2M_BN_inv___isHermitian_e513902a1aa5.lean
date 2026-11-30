-- Prove2me | solution 1 for P2M_BN_inv___isHermitian_e513902a1aa5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:06:53.87002+00:00
-- url     : https://prove2.me/submissions/2fa03221-f3be-45a3-b334-2b3fa8121287

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_f8.hex_12.Thm_P2M_BN___posDef_f3830e1e55b4


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (hq : ∀ i, 0 < q i) : ((𝒜 t q)⁻¹).IsHermitian :=
  (𝒜_posDef t q hq).isHermitian.inv
end BN
