-- Prove2me | Theorems.hex_3f.hex_84.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_Roots_PtEq_pts_eq__5742fe1dc5b4
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_Roots_PtEq_pts_eq__5742fe1dc5b4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:12:27.966339+00:00
-- url     : https://prove2.me/theorems/3f845a51-7591-5ee8-9992-e2bb225594a1
-- title:
--   P2 M Global Theory Companion Theory Ar Rec Fin Rd Roots Pt Eq pts eq  5742fe1dc5b4: P2 M Global Theory Companion Theory Ar Rec Fin Rd Roots Pt Eq pts eq  5742fe1dc5b4
-- statement:
--   The P2 M Global Theory Companion Theory Ar Rec Fin Rd Roots Pt Eq pts eq  5742fe1dc5b4 construction uses the P2 M Global Theory Companion Theory Ar Rec Fin Rd Roots Pt Eq pts eq  5742fe1dc5b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginGenericFrameFinal.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginGenericFrameFinal.lean#L33-L41

import Mathlib
import Definitions.hex_28.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFrameVec
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_53.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecFracExt
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ea.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameFinal
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open AlgebraicGeometry CategoryTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.PtEq
set_option backward.isDefEq.respectTransparency false

theorem P2M_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_Roots_PtEq_pts_eq__5742fe1dc5b4 {O' Ω R₀ : Type} [CommRing O'] [Field Ω] [CommRing R₀] (g : O' →+* Ω) (hg : Function.Injective g)
    {B : Scheme.{0}} (s : B ⟶ Sp R₀) [IsSeparated s] {a b : Sp O' ⟶ B} (h : spMap g ≫ a = spMap g ≫ b) : a = b := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Rec».«FinRd».«Roots».«PtEq».«pts_eq'» := P2M_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_Roots_PtEq_pts_eq__5742fe1dc5b4
