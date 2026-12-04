-- Prove2me | solution 2 for GlobalTheory.HolRead.Holo.rmul_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T21:18:53.352885+00:00
-- url     : https://prove2.me/submissions/2d7a4317-b091-4c1c-87b9-0d2b8d091a13

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_69.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramSchmidtFlagDomainOrthonormalFramesStatement
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFramesOfKilledNilpotentDerivativ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.HolRead Filter
open scoped Topology Classical
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.Holo
variable {E : Type} [Field E] {Ψ : Finset (E →+* ℂ)} {r : ℕ}
theorem solution (x : Frame Ψ r) : rmul x (oneFr Ψ r) = x := by
  funext τ a c
  rw [rmul_apply]
  simp [oneFr, Matrix.one_apply]
