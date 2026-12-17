-- Prove2me | Theorems.hex_17.hex_69.Thm_P2M_GlobalTheory_GramFamily_form_sum__a4ba6a5ef00f
-- name    : P2M_GlobalTheory_GramFamily_form_sum__a4ba6a5ef00f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:17:12.970706+00:00
-- url     : https://prove2.me/theorems/17697226-b1b5-548d-b083-895102b68e0f
-- title:
--   P2 M Global Theory Gram Family form sum  a4ba6a5ef00f: P2 M Global Theory Gram Family form sum  a4ba6a5ef00f
-- statement:
--   The P2 M Global Theory Gram Family form sum  a4ba6a5ef00f construction uses the P2 M Global Theory Gram Family form sum  a4ba6a5ef00f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramSmoothOfHolomorphicFrames.lean#L66-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramSmoothOfHolomorphicFrames.lean#L66-L74

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_87.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDerivAt0OfCart
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHom
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Definitions.hex_51.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDifferentiableOnTorsSq
import Definitions.hex_43.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramSmoothOfHolomorphicFrames
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_VerticalDeriv_isDerivAt0_unique
import Theorems.hex_76.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_ExpRows_isDerivAt0_comp_hom
import Theorems.hex_05.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_ExpRows_isDerivAt0_unique
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix
open Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo Formalism.L2.PjFree
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.PullbackSections
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.HodgeDomain GlobalTheory.LieMet GlobalTheory.CxPts GlobalTheory.TrueCx GlobalTheory.Toroidal GlobalTheory.ShFam
open GlobalTheory.TrueCx.TorHolo GlobalTheory.TrueCx.TorFrHolo
open ReciprocityTheory.ChartRestriction.G.PullbackSections.ExpRows (isDerivAt0_comp_hom isDerivAt0_unique)
open Filter Topology
open scoped ContDiff CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GramFamily

theorem P2M_GlobalTheory_GramFamily_form_sum__a4ba6a5ef00f {M : Type} [AddCommGroup M] [Module ℂ M] (h : M →ₗ[ℂ] M →ₗ⋆[ℂ] ℂ) {J : Type} [Fintype J]
    (u : J → M) (c d : J → ℂ) : h (∑ a, c a • u a) (∑ a, d a • u a) =
      ∑ a, ∑ a', (c a * starRingEnd ℂ (d a')) * h (u a) (u a') := by sorry

alias «GlobalTheory».«GramFamily».«form_sum₂» := P2M_GlobalTheory_GramFamily_form_sum__a4ba6a5ef00f
