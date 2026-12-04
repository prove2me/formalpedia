-- Prove2me | solution 1 for GlobalTheory.HolRead.Holo.rmul_assoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:10:44.51001+00:00
-- url     : https://prove2.me/submissions/9fb93c25-d7db-4a34-b45b-90c491954b32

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
namespace GlobalTheory.HolRead.Holo
theorem _root_.solution (x y z : Frame Ψ r) : rmul (rmul x y) z = rmul x (rmul y z) := by
  funext τ
  exact Matrix.mul_assoc (mat x τ) (mat y τ) (mat z τ)
end GlobalTheory.HolRead.Holo
