-- Prove2me | solution 1 for UpperTheory.V.Ws.Asm.end_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:53:54.676273+00:00
-- url     : https://prove2.me/submissions/98608b49-e0b9-44b0-85e8-cfbd68004233

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_1c.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_AlgHomResUnique
import Definitions.hex_b4.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SomeInOfLocZero
import Theorems.hex_c1.hex_cc.Thm_UpperTheory_V_Ws_PD_map_map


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
variable {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] {Φ : Fr O Γ} {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  {a : O →+* Λ} (X : Space Φ a) (J : Ideal X.B)
namespace UpperTheory.V.Ws.Asm
theorem _root_.solution {s t : PD Φ.ι Γ (ResidueField Λ)} (h : Φ.Linked ((residue Λ).comp a) s t) :
    ∃ x : X.A →ₐ[Λ] ResidueField Λ, X.P.map (x : X.A →+* ResidueField Λ) = t := by
  obtain ⟨Q, hQ, -, rfl⟩ := h
  obtain ⟨f, rfl, -⟩ := X.line Q hQ
  refine ⟨((aeval (1 : ResidueField Λ) : (ResidueField Λ)[X] →ₐ[ResidueField Λ] ResidueField Λ).restrictScalars Λ).comp f, ?_⟩
  rw [PD.map_map]
  congr 1
end UpperTheory.V.Ws.Asm
