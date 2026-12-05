-- Prove2me | solution 1 for GlobalTheory.TorFin.TorusExp.dot_swap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:50:43.182356+00:00
-- url     : https://prove2.me/submissions/d281ee5e-765e-4533-93dc-67e3fd1550b1

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_24.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExponentialProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.TorusExp
variable {n : ℕ}
theorem solution {J : Matrix (Fin n) (Fin n) ℂ} (hJ : Jᴴ = J) (u v : Fin n → ℂ) :
    (star u ᵥ* J) ⬝ᵥ v = star ((star v ᵥ* J) ⬝ᵥ u) := by
  rw [← dotProduct_mulVec, star_dotProduct, star_mulVec, hJ]
