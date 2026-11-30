-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlockMulti.coordTie_of_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:51:06.792458+00:00
-- url     : https://prove2.me/submissions/5b7579db-d3f5-4ff3-a18c-24582781e4a9

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_b8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZarhinBundleKernelFirstCoordEquations
import Definitions.hex_73.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsCoordTieStatement
import Definitions.hex_37.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsJoinBlocks
import Theorems.hex_15.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_AddBlockMulti_specializes_of_openImm
import Theorems.hex_68.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_AddBlockMulti_inChart_push
import Theorems.hex_fd.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_AddBlockMulti_exists_push
import Theorems.hex_31.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_ProjCoord_genMap_push
import Theorems.hex_e9.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_ProjCoord_regAt_push
import Theorems.hex_8b.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Retie_exists_push
import Theorems.hex_a2.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Retie_inChart_push


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AddBlockMulti
open GlobalTheory.CompanionTheory.Ar.ProjCoord
variable {X Y : Scheme.{0}} {Ω : Type} [Field Ω]
variable (ζ : Spec (CommRingCat.of Ω) ⟶ Y) (f : Y ⟶ X) [IsOpenImmersion f]
variable {ζ f}
namespace GlobalTheory.CompanionTheory.Ar.AddBlockMulti
theorem _root_.solution {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
    (hR : ∀ q : X, genPt (ζ ≫ f) ⤳ q → q ∈ Set.range f) (h : CoordTie o (ζ ≫ f) x) : CoordTie o ζ x := by
  refine ⟨⟨?_, fun p => ?_⟩, fun p => ?_, fun c hc => ?_, fun c hc a => ?_⟩
  · have hb : Function.Bijective (f.stalkMap (ζ (IsLocalRing.closedPoint Ω))).hom :=
      ConcreteCategory.bijective_of_isIso _
    have h1 := h.gen.bij
    rw [Scheme.stalkClosedPointTo_comp ζ f] at h1
    exact (Function.Bijective.of_comp_iff _ hb).1 h1
  · have h1 := h.gen.inj (push ζ f p)
    rw [genMap_push] at h1
    have hb : Function.Bijective (f.stalkMap p.1).hom := ConcreteCategory.bijective_of_isIso _
    exact (Function.Injective.of_comp_iff' _ hb).1 h1
  · obtain ⟨c, hc⟩ := h.cover (push ζ f p)
    exact ⟨c, (inChart_push ζ f x c p).1 hc⟩
  · obtain ⟨U, hU, hq⟩ := h.affine c hc
    have hle : U ≤ f.opensRange := fun q hqU => hR q ((hq q).1 hqU).1
    refine ⟨f ⁻¹ᵁ U, ?_, fun y => ⟨fun hy => ?_, ?_⟩⟩
    · have e : f ''ᵁ (f ⁻¹ᵁ U) = U := by
        rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
        exact inf_eq_right.2 hle
      rw [← f.isAffineOpen_iff_of_isOpenImmersion, e]
      exact hU
    · obtain ⟨h1, h2⟩ := (hq (f y)).1 hy
      have h1' := specializes_of_openImm ζ f h1
      exact ⟨h1', (inChart_push ζ f x c ⟨y, h1'⟩).1 h2⟩
    · rintro ⟨h1, h2⟩
      exact (hq (f y)).2 ⟨(push ζ f ⟨y, h1⟩).2, (inChart_push ζ f x c ⟨y, h1⟩).2 h2⟩
  · rw [h.ring c hc a]
    constructor
    · intro H p hp
      have := H (push ζ f p) ((inChart_push ζ f x c p).2 hp)
      rwa [regAt_push] at this
    · intro H q hq
      obtain ⟨p, rfl⟩ := exists_push hR q
      rw [regAt_push]
      exact H p ((inChart_push ζ f x c p).1 hq)
end GlobalTheory.CompanionTheory.Ar.AddBlockMulti
