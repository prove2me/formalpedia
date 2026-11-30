-- Prove2me | solution 1 for UpperTheory.Reformulated.B.LocallyConstantOfOpen.ho_locConst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:34:14.564557+00:00
-- url     : https://prove2.me/submissions/b2c1132f-b923-438f-a428-5de140459f0c

import Mathlib
import Definitions.hex_7e.hex_90.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOfOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.LocallyConstantOfOpen
theorem _root_.solution :
    ∀ {Γ A : Type} [inst : Group Γ] [inst_1 : TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [inst_3 : Group A] (ψ : Γ →* A), IsOpen (↑ψ.ker : Set Γ) → IsLocallyConstant (⇑ψ : Γ → A) := by
  intro Γ A _ _ _ _ ψ h
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' (ψ.ker : Set Γ),
    h.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · change x⁻¹ * x ∈ ψ.ker
    simp [MonoidHom.mem_ker]
  · intro y hy
    have hy' : ψ (x⁻¹ * y) = 1 := hy
    rw [map_mul, map_inv, inv_mul_eq_one] at hy'
    exact hy'.symm
end UpperTheory.Reformulated.B.LocallyConstantOfOpen
