-- Prove2me | solution 2 for GlobalTheory.HolRead.Holo.rmul_invFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:18:11.14619+00:00
-- url     : https://prove2.me/submissions/a39d6cd6-e85f-4ee2-b210-15a8f836fda1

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
theorem _root_.solution {x : Frame Ψ r} (hx : ∀ τ, (mat x τ).det ≠ 0) : rmul x (invFr x) = oneFr Ψ r := by
  funext τ
  exact Matrix.mul_nonsing_inv (mat x τ) (hx τ).isUnit
end GlobalTheory.HolRead.Holo
