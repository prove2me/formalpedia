-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlockMulti.coordTie_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:47:31.980897+00:00
-- url     : https://prove2.me/submissions/699054fb-ae8e-4c50-8f74-66f42729679d

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_b8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZarhinBundleKernelFirstCoordEquations
import Definitions.hex_73.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsCoordTieStatement
import Definitions.hex_37.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsJoinBlocks
import Theorems.hex_68.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_AddBlockMulti_inChart_push
import Theorems.hex_48.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_AddBlockMulti_coordTie_push
import Theorems.hex_d5.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_AddBlockMulti_coordTie_of_push
import Theorems.hex_03.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_AddBlockMulti_spec_int_hom_ext
import Theorems.hex_e9.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_AddBlockMulti_exists_openModel
import Theorems.hex_a2.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Retie_inChart_push
import Theorems.hex_05.hex_cf.Thm_GlobalTheory_T_join_coords_coordTie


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
theorem _root_.solution {κ κ' : Type} [Finite κ] [Finite κ'] {x : κ → Ω} {w : κ' → Ω}
    {ξ : Spec (CommRingCat.of Ω) ⟶ X} (h : CoordTie ℤ ξ x) (hw : ∀ p : Cpt ξ, ∃ l, InChart ξ w l p) :
    CoordTie ℤ ξ (joinCo (RingHom.id Ω) x w) := by
  obtain ⟨Y, ζ, f, _, rfl, hR, hall⟩ := exists_openModel h
  let M : PModel ℤ x :=
    { X := Y
      ξ := ζ
      s := Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Int.castRingHom _))
      hover := spec_int_hom_ext _ _
      all := hall
      tie := coordTie_of_push hR h }
  refine coordTie_push hR (GlobalTheory.T.join_coords_coordTie ℤ Ω κ x M κ' w fun p => ?_)
  obtain ⟨l, hl⟩ := hw (push ζ f p)
  exact ⟨l, (inChart_push ζ f w l p).1 hl⟩
end GlobalTheory.CompanionTheory.Ar.AddBlockMulti
