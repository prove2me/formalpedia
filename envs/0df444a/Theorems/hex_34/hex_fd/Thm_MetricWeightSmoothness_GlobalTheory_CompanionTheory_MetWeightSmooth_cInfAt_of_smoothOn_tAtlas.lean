-- Prove2me | Theorems.hex_34.hex_fd.Thm_MetricWeightSmoothness_GlobalTheory_CompanionTheory_MetWeightSmooth_cInfAt_of_smoothOn_tAtlas
-- name    : MetricWeightSmoothness.GlobalTheory.CompanionTheory.MetWeightSmooth.cInfAt_of_smoothOn_tAtlas
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:58:12.296837+00:00
-- url     : https://prove2.me/theorems/34fd0120-8961-5a65-9b6d-b30c68e9c448
-- title:
--   Met Weight Smooth: c Inf At of smooth On t Atlas
-- statement:
--   The Met Weight Smooth construction uses the c Inf At of smooth On t Atlas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetWeightIsCInfOfPotential.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetWeightIsCInfOfPotential.lean#L32-L45

import Mathlib
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PnPosOfGeneratesAt
import Definitions.hex_d4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetWeightIsCInfOfPotential
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MetricWeightSmoothness
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CxPts GlobalTheory.Mean4O.CombForm
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
open MetricWeightSmoothness.GlobalTheory MetricWeightSmoothness.GlobalTheory.CompanionTheory MetricWeightSmoothness.GlobalTheory.CompanionTheory.MetWeightSmooth

theorem MetricWeightSmoothness.GlobalTheory.CompanionTheory.MetWeightSmooth.cInfAt_of_smoothOn_tAtlas {F : Type} [Field F] {σ : F →+* ℂ} {Y : Var F} {e : ℕ} {X : Type} [TopologicalSpace X]
    {A : FinHolAtlas e X} {h : X ≃ₜ Pts Y σ} (hA : IsAlgAtlas (tAtlas A h)) {U : Set X} (hU : IsOpen U) {φ : X → ℝ}
    (hφ : A.SmoothOn U φ) {y : Pts Y σ} (hy : h.symm y ∈ U) : CInfAt (fun z => φ (h.symm z)) y := by sorry
