-- Prove2me | Theorems.hex_44.hex_ec.Thm_GlobalTheory_ArchLim_CurvFam_exists_curvBound
-- name    : GlobalTheory.ArchLim.CurvFam.exists_curvBound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:02:07.440651+00:00
-- url     : https://prove2.me/theorems/44ec5dd5-7b37-54f4-a1cf-2d8fab1ffa50
-- title:
--   Curv Fam: exists curv Bound
-- statement:
--   The Curv Fam construction uses the exists curv Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySettingOfPositivePotential.lean#L437-L521
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySettingOfPositivePotential.lean#L437-L521

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatementStatement
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_8e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrection
import Definitions.hex_c5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelChartFlag
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousOnFrameDirectionsInverse
import Definitions.hex_d5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeNearPoint
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_31.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingOfPositivePotential
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm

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
open GlobalTheory GlobalTheory.ArchLim GlobalTheory.ArchLim.CurvFam
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.CovTest GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (part IsDens chernMat emb)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open ReciprocityTheory.AnForm.M (LocPot FinHolAtlas IsPotential IsSection)
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsProjective IsIrreducibleAnalytic IsIrreducibleComponent regularLocus regIntegral normSec absLogNorm boundary rFun poincarePot IsBoundarySetting)
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder ENNReal Classical
set_option maxHeartbeats 800000

theorem GlobalTheory.ArchLim.CurvFam.exists_curvBound : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (x : ToroidalCompactificationData s) (σ : κ.c.F →+* ℂ) [CompactSpace (CxPts (genStr s.T.Z) σ)] (α : LocPot (CxPts (genStr s.T.Z) σ)) (Λ : Fin x.m → LocPot (CxPts (genStr s.T.Z) σ)) (sg : Fin x.m → CxPts (genStr s.T.Z) σ → CxPts (genStr s.T.Z) σ → ℂ) (t : ℝ), IsPotential (manifold s.T.Z σ).finAtlas α → ReciprocityTheory.AnForm.M.IsPosPot (manifold s.T.Z σ).finAtlas α → GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.IsBoundary (manifold s.T.Z σ).finAtlas Λ sg (fun i => {y | LiesIn y (x.cpt i)}) → (∀ i y, GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.normSec (Λ i) (sg i) y = x.nrm σ i y) → 0 < t → GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.ScalarBounds Λ sg (fun i => {y | LiesIn y (x.cpt i)}) → GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.IsPotentialOn (manifold s.T.Z σ).finAtlas (⋃ i, {y | LiesIn y (x.cpt i)})ᶜ (GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.poincarePot α Λ sg t) → GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.TwoSided (manifold s.T.Z σ).finAtlas α Λ sg (fun i => {y | LiesIn y (x.cpt i)}) t → (∃ C : ℝ, 0 < C ∧ GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.GrowthBounds (manifold s.T.Z σ).finAtlas α Λ sg (fun i => {y | LiesIn y (x.cpt i)}) t C) → (∀ (ψ : OpenPartialHomeomorph (CxPts (genStr s.T.Z) σ) (Fin S.Dw.dim → ℂ)) (σ' : Fin x.m → Option (Fin S.Dw.dim)), GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.IsAdaptedPolydisc (manifold s.T.Z σ).finAtlas (fun i => {y | LiesIn y (x.cpt i)}) ψ σ' → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ (∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.ball (0 : Fin S.Dw.dim → ℂ) ρ, ψ.symm z ∉ ⋃ i, {y | LiesIn y (x.cpt i)} → C⁻¹ * GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.tSum σ' z ≤ GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.rTot Λ sg (ψ.symm z) ∧ GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.rTot Λ sg (ψ.symm z) ≤ C * GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.tSum σ' z) ∧ ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.ball (0 : Fin S.Dw.dim → ℂ) ρ, ψ.symm z ∉ ⋃ i, {y | LiesIn y (x.cpt i)} → ∀ w, C⁻¹ * GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.modelAt σ' z w ≤ GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.formAt ψ (GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.poincarePot α Λ sg t) z w ∧ GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.formAt ψ (GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.poincarePot α Λ sg t) z w ≤ C * GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms.modelAt σ' z w) → ∃ C : ℝ, CurvBound x σ (poincarePot α Λ sg t) C := by sorry
