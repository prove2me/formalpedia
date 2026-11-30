-- Prove2me | solution 1 for UpperTheory.V.Ws.Pp.SpTri.of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:36:22.51484+00:00
-- url     : https://prove2.me/submissions/3aa48d4e-be73-428b-b8c1-d27118508a10

import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
import Definitions.hex_79.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SymplecticIwahori_OfMap
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
noncomputable section
open IsLocalRing Polynomial UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Pp
namespace UpperTheory.V.Ws.Pp
namespace SpTri
theorem _root_.solution {ι A C C' : Type} [CommRing A] [CommRing C] [CommRing C'] {M : ι → M4 A} {P : ι → Fin 4 → A[X]}
    {φ : A →+* C} {u : M4 C} (ψ : C →+* C') (hψ : Function.Injective ψ) (h : SpTri M P (ψ.comp φ) (u.map ψ)) :
    SpTri M P φ u := by
  have a : ∀ Y : M4 C, adj (Y.map ψ) = (adj Y).map ψ := fun Y => by
    ext i j
    simp only [adj_apply, Matrix.map_apply, map_zsmul]
  have e : ∀ g, adj (u.map ψ) * (M g).map (ψ.comp φ) * u.map ψ = (adj u * (M g).map φ * u).map ψ := fun g => by
    rw [a, Matrix.map_mul, Matrix.map_mul]
    rfl
  refine ⟨?_, fun g => ⟨fun i j hij => hψ ?_, fun i => hψ ?_⟩⟩
  · have := h.1
    unfold IsGSp at this ⊢
    rw [a, ← Matrix.map_mul, one_smul, ← Matrix.map_one ψ (map_zero ψ) (map_one ψ)] at this
    rw [one_smul]
    exact Matrix.map_injective hψ this
  · have := (h.2 g).1 i j hij
    rwa [e, Matrix.map_apply, ← map_zero ψ] at this
  · have := (h.2 g).2 i
    rwa [e, Matrix.map_apply, ← hom_eval₂, ← map_zero ψ] at this
end SpTri
end UpperTheory.V.Ws.Pp
