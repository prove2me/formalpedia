-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFrames.isEigFrame_of_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:44:33.89948+00:00
-- url     : https://prove2.me/submissions/0abd4558-57a6-4e91-a808-ea9e715d2231

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_87.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRank
import Definitions.hex_e1.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalLieModelExtendsStatement
import Definitions.hex_fc.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFrameSpecializesStatement
import Definitions.hex_21.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenvectorComplexPointStatement
import Definitions.hex_1b.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsActionComplexPointStatement
import Definitions.hex_17.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointValueHolomorphic
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_ae.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_isTanAt
import Theorems.hex_93.hex_a8.Thm_GlobalTheory_T_eigenvector_complex_point
import Theorems.hex_62.hex_10.Thm_GlobalTheory_T_exists_action_complex_point
import Theorems.hex_70.hex_54.Thm_GlobalTheory_T_lattice_frame_specializes
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFrames
open GlobalTheory.CompanionTheory.Ar.LieVB GlobalTheory.CompanionTheory.Ar.LieTangent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.CompanionTheory.Ar.LocFrames
theorem _root_.solution {Y : Model Xo c β} {U : Set (Xo.XF c)} (Z : CptOver Y U) (σ : c.F →+* ℂ)
    (y : Sp ℂ ⟶ Xo.XF c) (τ : E →+* ℂ) (n : ℕ) (e : Fin n → Z.V) (v : Vecs y n)
    (v' : Fin n → (epsAt (y ≫ Y.j) ⟶ Y.t.G)) (h : genPt (Z.ξ₀ ≫ Y.j) ⤳ centre (y ≫ Y.j))
    (hO : ∀ x : c.F, ∃ a b : O, β b ≠ 0 ∧ x * β b = β a) (hy : y ≫ pullback.snd _ _ = spMap σ)
    (hL : LieMult Xo.univ.t.act (under y) (σ.comp (tauIn c τ)) n)
    (h3 : ∃ g : ℕ, ∃ b : Fin g → Z.V, Z.M.lat.IsFrameAt b ⟨centre (y ≫ Y.j), h⟩ ∧ ∃ S : Finset (Fin g),
      Z.eig τ ⟨centre (y ≫ Y.j), h⟩ = Submodule.span (regAt _ ⟨centre (y ≫ Y.j), h⟩) (b '' S))
    (hf : (Z.eig τ).IsFrameAt e ⟨centre (y ≫ Y.j), h⟩)
    (hval : ∀ i, Z.M.ValAt (y ≫ Y.j) (e i) (v' i)) (hsame : ∀ i, SameVec Y y (v i) (v' i)) :
    IsEigFrame Xo.univ.t.act (under y) (σ.comp (tauIn c τ)) v := by
  haveI : Smooth Y.t.G.hom := Y.t.semi.smooth
  obtain ⟨EC, _, _, N, ρ, hρ, hD⟩ := GlobalTheory.T.exists_action_complex_point E H D l Xo c O β Y y
  have hex : ∀ i, ∃ w, N.pt w = v' i := fun i => N.onto _ (hval i).isTanAt
  choose w hw using hex
  obtain ⟨g, b, hb, S, hS⟩ := h3
  have hval' : ∀ i, Z.M.ValAt (y ≫ Y.j) (e i) (N.pt (w i)) := fun i => by rw [hw]; exact hval i
  refine hD _ n v w hL (fun i => by rw [hw]; exact hsame i) ?_ fun i => ?_
  · exact GlobalTheory.T.lattice_frame_specializes Y.X Y.t.G Z.Ω (Z.ξ₀ ≫ Y.j) Z.V Z.M ℂ (y ≫ Y.j) h EC N g n b S e (Z.eig τ) w Z.gen hb hS hf
      hval'
  · have hmem : e i ∈ Z.eig τ ⟨centre (y ≫ Y.j), h⟩ := by
      rw [hf.2]
      exact Submodule.subset_span ⟨i, rfl⟩
    exact GlobalTheory.T.eigenvector_complex_point E H D l Xo c O β Y U Z σ y EC N ρ (tauIn c τ) (e i) (w i) hO hy hρ hmem.2 (hval' i)
end GlobalTheory.CompanionTheory.Ar.LocFrames
