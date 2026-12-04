-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.glChar_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:17:39.599245+00:00
-- url     : https://prove2.me/submissions/70beaf92-dd50-4552-969d-744b7ffb6fda

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
variable (K : Type) [Field K] [CharZero K] {n : ℕ} (χ : GL (Fin n) K →* K)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (g : GL (Fin n) K) : χ g ≠ 0 := by
  intro h
  have h1 : χ g * χ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [h, zero_mul] at h1
  exact zero_ne_one h1
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
