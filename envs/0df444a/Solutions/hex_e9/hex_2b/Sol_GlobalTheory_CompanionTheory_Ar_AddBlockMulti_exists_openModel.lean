-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlockMulti.exists_openModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:04:34.652254+00:00
-- url     : https://prove2.me/submissions/a8a7e0a3-0dea-423c-9c9a-c6ae8149d26a

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_b8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZarhinBundleKernelFirstCoordEquations
import Definitions.hex_73.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsCoordTieStatement
import Definitions.hex_37.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsJoinBlocks
import Theorems.hex_15.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_AddBlockMulti_specializes_of_openImm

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
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.AddBlockMulti
theorem _root_.solution {κ : Type} {x : κ → Ω} {ξ : Spec (CommRingCat.of Ω) ⟶ X} (h : CoordTie ℤ ξ x) :
    ∃ (Y : Scheme.{0}) (ζ : Spec (CommRingCat.of Ω) ⟶ Y) (f : Y ⟶ X) (_ : IsOpenImmersion f), ζ ≫ f = ξ ∧
      (∀ q : X, genPt ξ ⤳ q → q ∈ Set.range f) ∧ ∀ q : Y, genPt ζ ⤳ q := by
  let W : X.Opens := sSup {U : X.Opens | ∀ q ∈ U, genPt ξ ⤳ q}
  have hW : ∀ q ∈ W, genPt ξ ⤳ q := by
    intro q hq
    obtain ⟨U, hU, hqU⟩ := TopologicalSpace.Opens.mem_sSup.1 hq
    exact hU q hqU
  have hC : ∀ q : X, genPt ξ ⤳ q → q ∈ W := by
    intro q hq
    obtain ⟨c, hc⟩ := h.cover ⟨q, hq⟩
    obtain ⟨U, -, hU⟩ := h.affine c hc.1
    refine TopologicalSpace.Opens.mem_sSup.2 ⟨U, fun r hr => ((hU r).1 hr).1, (hU q).2 ⟨hq, hc⟩⟩
  have hr : Set.range ξ ⊆ Set.range W.ι := by
    rintro _ ⟨z, rfl⟩
    have hz : z = IsLocalRing.closedPoint Ω := Subsingleton.elim _ _
    subst hz
    rw [Scheme.Opens.range_ι]
    exact hC _ specializes_rfl
  have e : IsOpenImmersion.lift W.ι ξ hr ≫ W.ι = ξ := IsOpenImmersion.lift_fac _ _ _
  have hR : ∀ q : X, genPt ξ ⤳ q → q ∈ Set.range W.ι := fun q hq => by
    rw [Scheme.Opens.range_ι]
    exact hC q hq
  refine ⟨W, IsOpenImmersion.lift W.ι ξ hr, W.ι, inferInstance, e, hR, fun q => ?_⟩
  refine specializes_of_openImm _ W.ι ?_
  rw [e]
  exact hW _ q.2
end GlobalTheory.CompanionTheory.Ar.AddBlockMulti
