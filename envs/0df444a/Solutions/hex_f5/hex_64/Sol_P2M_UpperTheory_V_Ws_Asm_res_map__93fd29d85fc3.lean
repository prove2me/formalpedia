-- Prove2me | solution 1 for P2M_UpperTheory_V_Ws_Asm_res_map__93fd29d85fc3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:44:09.659221+00:00
-- url     : https://prove2.me/submissions/7ecc2d90-1886-4fb0-9800-921683a616b6

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_1c.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_AlgHomResUnique
import Definitions.hex_b4.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SomeInOfLocZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Asm
variable {O Γ R R' : Type} [CommRing O] [Group Γ] [CommRing R] [CommRing R'] {Φ : Fr O Γ} {a : O →+* R} {P : PD Φ.ι Γ R}
namespace UpperTheory.V.Ws.Asm
theorem _root_.solution (h : Φ.Res a P) (f : R →+* R') : Φ.Res (f.comp a) (P.map f) := by
  have e : ∀ (S : Finset (ℤ × ℤ)) (X : M4 R), SuppM S X → SuppM S (X.map f) := fun S X hX i j h1 h2 => by
    rw [Matrix.map_apply, hX i j h1 h2, map_zero]
  refine ⟨fun g i => congrArg f (h.diag g i), fun v s hs i => ?_, ?_⟩
  · rw [PD.map_ψ, h.char v s hs i]; rfl
  · exact h.shape.imp (fun k => ⟨fun g => e _ _ (k.1 g), fun v => e _ _ (k.2 v)⟩) fun k g => e _ _ (k g)
end UpperTheory.V.Ws.Asm
