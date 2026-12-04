-- Prove2me | solution 1 for Formalism.L2.Ker.latSum_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:15:29.749264+00:00
-- url     : https://prove2.me/submissions/ba7e9c9b-8ef8-44cd-afef-a3d0bb9e015c

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Ker
theorem _root_.solution {H M : Type} [AddCommGroup H] [Module (𝓞 E) H] [AddCommMonoid M] (Φ : H ≃ₗ[𝓞 E] H)
    (A B : Submodule (𝓞 E) H) (F : H → M) (hF : ∀ x z, z ∈ B.map (Φ : H →ₗ[𝓞 E] H) → F (x + z) = F x) :
    latSum (A.map (Φ : H →ₗ[𝓞 E] H)) (B.map (Φ : H →ₗ[𝓞 E] H)) F = latSum A B (fun x => F (Φ x)) := by
  unfold latSum
  let eA : ↥A ≃ₗ[𝓞 E] ↥(A.map (Φ : H →ₗ[𝓞 E] H)) := Φ.submoduleMap A
  have hq : (B.comap A.subtype).map (eA : ↥A →ₗ[𝓞 E] ↥(A.map (Φ : H →ₗ[𝓞 E] H))) = (B.map (Φ : H →ₗ[𝓞 E] H)).comap (A.map (Φ : H →ₗ[𝓞 E] H)).subtype := by
    ext x
    rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_map_equiv]
    rfl
  let q := Submodule.Quotient.equiv _ _ eA hq
  rw [← finsum_comp_equiv q.toEquiv]
  apply finsum_congr
  intro w
  set s := Function.surjInv (Submodule.Quotient.mk_surjective (B.comap A.subtype)) w
  set r := Function.surjInv (Submodule.Quotient.mk_surjective ((B.map (Φ : H →ₗ[𝓞 E] H)).comap (A.map (Φ : H →ₗ[𝓞 E] H)).subtype)) (q.toEquiv w)
  have hs : Submodule.Quotient.mk s = w := Function.surjInv_eq _ w
  have hr : Submodule.Quotient.mk r = q.toEquiv w := Function.surjInv_eq _ _
  have hrs : Submodule.Quotient.mk r = (Submodule.Quotient.mk (eA s) : ↥(A.map (Φ : H →ₗ[𝓞 E] H)) ⧸ (B.map (Φ : H →ₗ[𝓞 E] H)).comap (A.map (Φ : H →ₗ[𝓞 E] H)).subtype) := by
    rw [hr, ← hs]; rfl
  rw [Submodule.Quotient.eq] at hrs
  have hd : ((r : H) - Φ (s : H)) ∈ B.map (Φ : H →ₗ[𝓞 E] H) := hrs
  have := hF (Φ (s : H)) _ hd
  rw [add_sub_cancel] at this
  exact this
end Formalism.L2.Ker
