-- Prove2me | solution 1 for GlobalTheory.RightEnd.step_killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:20:19.821763+00:00
-- url     : https://prove2.me/submissions/44bc2fc1-6d5f-4fb0-9352-f2b0c67e53b4

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_4d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRight
import Theorems.hex_41.hex_72.Thm_GlobalTheory_RightEnd_map_aeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.RightEnd
open Polynomial
variable {G V Y : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
namespace GlobalTheory.RightEnd
theorem _root_.solution {ρ : Representation ℂ G V} {σ : Representation ℂ G Y} (B A : Subrepresentation ρ)
    (φ : (subQuot B A).Equiv σ) (z : G) (q : ℂ[X]) (h : aeval (σ z) q = 0) :
    ∀ w ∈ B.toSubmodule, aeval (ρ z) q w ∈ A.toSubmodule := by
  intro w hw
  have h4 := map_aeval (φ.toLinearEquiv.toLinearMap ∘ₗ Submodule.mkQ _) (B.toRepresentation z) _
    (fun v => Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap _
      (Submodule.Quotient.mk v)) q ⟨w, hw⟩
  rw [h, LinearMap.zero_apply] at h4
  have h5 := (Submodule.Quotient.mk_eq_zero (A.toSubmodule.comap B.toSubmodule.subtype)).1
    ((map_eq_zero_iff _ φ.toLinearEquiv.injective).1 h4)
  have h6 := map_aeval B.toSubmodule.subtype (B.toRepresentation z) (ρ z) (fun _ => rfl) q ⟨w, hw⟩
  rw [Submodule.mem_comap, h6] at h5
  exact h5
end GlobalTheory.RightEnd
