-- Prove2me | solution 1 for GlobalTheory.Specialise.HasCoords.spMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T10:20:17.869472+00:00
-- url     : https://prove2.me/submissions/ada77e17-25b0-4f71-b41b-69a496ec5986

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Specialise
open GlobalTheory.Points GlobalTheory.AmpleSpan
variable {A : Type} [CommRing A] {X Y : Scheme.{0}} {H : LB X} {ι : Type*} {t : ι → LB.Sec H}
  {x : Sp A ⟶ X} {c : ι → A}
namespace GlobalTheory.Specialise
namespace HasCoords
theorem _root_.solution (h : HasCoords x t c) {A' : Type} [CommRing A'] (σ : A →+* A') :
    HasCoords (spMap σ ≫ x) t fun l => σ (c l) := by
  obtain ⟨k, hk, u, hu⟩ := h
  exact ⟨k, le_preimage_comp _ x hk (le_preimage_top _), Units.map σ.toMonoidHom u, fun l => by
    rw [valR_spMap_comp σ x _ hk, hu, map_mul]; rfl⟩
end HasCoords
end GlobalTheory.Specialise
