-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal.not_inFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:50:13.196604+00:00
-- url     : https://prove2.me/submissions/0dfc5cc4-4212-4442-aabb-cef30d8fdfad

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_da.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValues
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_31.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuesOfFrame
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal
namespace GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {L : Type} [Field L] [CharZero L]
    (z : Sp L ⟶ X) (h : genPt ξ ⤳ centre z) (r : ℕ) (hr : r.Prime) : ¬ InFibre ξ r ⟨centre z, h⟩ := by
  have hu : IsUnit ((r : X.presheaf.stalk (centre z))) := by
    have hv : IsUnit ((Scheme.stalkClosedPointTo z).hom (r : X.presheaf.stalk (centre z))) := by
      rw [map_natCast]
      exact (Nat.cast_ne_zero.2 hr.ne_zero).isUnit
    haveI : IsLocalHom (Scheme.stalkClosedPointTo z).hom :=
      inferInstanceAs (IsLocalHom (Scheme.stalkClosedPointTo z).hom)
    exact isUnit_of_map_unit _ _ hv
  obtain ⟨g, hg⟩ := hu.exists_right_inv
  have h1 : (r : Ω) * genMap ξ ⟨centre z, h⟩ g = 1 := by
    have := congrArg (genMap ξ ⟨centre z, h⟩) hg
    rwa [map_mul, map_natCast, map_one] at this
  have h0 : (r : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one h1
  exact not_not.2 ⟨h0, natCast_mem _ _, ⟨g, eq_inv_of_mul_eq_one_right h1⟩⟩
end GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FrameVal
