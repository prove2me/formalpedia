-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HF.fullTorsion_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:25:11.220559+00:00
-- url     : https://prove2.me/submissions/6dec23c3-a605-43c0-a31e-66edba636d4c

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_22.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenericWeilPairing
import Definitions.hex_50.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TateIsoPullbackEquiv
import Definitions.hex_c8.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModuleModNBasisStatement
import Definitions.hex_b8.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveRootHodgeCpt
import Theorems.hex_c8.hex_bd.Thm_GlobalTheory_LiePull_exists_pushEquiv
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HF
namespace GlobalTheory.CompanionTheory.Ar.HF
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}}
    (t : SAB H X) (t' : SAB H X') (f : X' ⟶ X) (m : SABMap t' t f) {Ω : Type} [Field Ω] (ξ' : Sp Ω ⟶ X')
    (q : Sp Ω ⟶ X) (hq : q = ξ' ≫ f) (n : ℕ) (h : FullTorsion t'.G ξ' n) : FullTorsion t.G q n := by
  intro k _ i g hg
  have hr : spMap i ≫ q = (spMap i ≫ ξ') ≫ f := by rw [hq, Category.assoc]
  obtain ⟨e, he⟩ := GlobalTheory.LiePull.exists_pushEquiv m.cart (Over.mk (spMap i ≫ ξ')) (spMap i ≫ q) hr
  have h1 : (e.symm g) ^ n = 1 := by rw [← map_pow, hg, map_one]
  obtain ⟨x, hx⟩ := h k i (e.symm g) h1
  obtain ⟨e₀, he₀⟩ := GlobalTheory.LiePull.exists_pushEquiv m.cart (Over.mk ξ') q hq
  refine ⟨e₀ x, ?_⟩
  have h2 := he (e.symm g)
  rw [MulEquiv.apply_symm_apply] at h2
  rw [he₀, h2, hx, Category.assoc]
end GlobalTheory.CompanionTheory.Ar.HF
