-- Prove2me | solution 1 for GlobalTheory.SuperconnSmooth.imPart_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:54:12.308997+00:00
-- url     : https://prove2.me/submissions/3bdd6793-d63a-4a5d-a14f-9bf0c700bbe8

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SuperconnSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} [FiniteDimensional ℂ E]
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
namespace GlobalTheory.SuperconnSmooth
theorem _root_.solution (b : E) (hd : ((τ b).map Complex.im).det ≠ 0) :
    (imPart τ b)⁻¹ = ((τ b).map Complex.im)⁻¹.map (fun t : ℝ => (t : ℂ)) := by
  apply Matrix.inv_eq_left_inv
  have e : imPart τ b = ((τ b).map Complex.im).map Complex.ofRealHom := rfl
  have e' : ((τ b).map Complex.im)⁻¹.map (fun t : ℝ => (t : ℂ)) =
    ((τ b).map Complex.im)⁻¹.map Complex.ofRealHom := rfl
  rw [e, e', ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (Ne.isUnit hd),
    Matrix.map_one _ (map_zero _) (map_one _)]
end GlobalTheory.SuperconnSmooth
