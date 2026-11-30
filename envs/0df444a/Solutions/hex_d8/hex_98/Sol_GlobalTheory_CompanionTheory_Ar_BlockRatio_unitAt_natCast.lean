-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BlockRatio.unitAt_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:11:49.300964+00:00
-- url     : https://prove2.me/submissions/586eb3f4-f0b7-449c-b295-e2503b3363dd

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_00.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBound
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BlockRatio
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.BlockRatio
theorem _root_.solution [CharZero Ω] {L : Type} [Field L] [CharZero L] {zz : Spec (CommRingCat.of L) ⟶ X}
    (h : genPt ξ ⤳ centre zz) {r : ℕ} (hr : r ≠ 0) : unitAt ξ ⟨centre zz, h⟩ (r : Ω) := by
  have hu : IsUnit ((r : X.presheaf.stalk (centre zz))) := (inferInstance : IsLocalHom (Scheme.stalkClosedPointTo zz).hom).map_nonunit _ (IsUnit.mk0 _
      ((map_natCast (Scheme.stalkClosedPointTo zz).hom r).trans_ne ((Nat.cast_ne_zero (R := L)).2 hr)))
  obtain ⟨u, hu⟩ := hu
  have hv : genMap ξ ⟨centre zz, h⟩ (u : X.presheaf.stalk (centre zz)) = (r : Ω) := by
    rw [hu, map_natCast]
  refine ⟨Nat.cast_ne_zero.2 hr, ⟨_, hv⟩, ⟨((u⁻¹ : (X.presheaf.stalk (centre zz))ˣ) : _), ?_⟩⟩
  rw [← hv]
  exact map_units_inv _ u
end GlobalTheory.CompanionTheory.Ar.BlockRatio
