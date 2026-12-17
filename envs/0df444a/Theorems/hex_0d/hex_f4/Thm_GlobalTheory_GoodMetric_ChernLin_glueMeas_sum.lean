-- Prove2me | Theorems.hex_0d.hex_f4.Thm_GlobalTheory_GoodMetric_ChernLin_glueMeas_sum
-- name    : GlobalTheory.GoodMetric.ChernLin.glueMeas_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:13:12.688432+00:00
-- url     : https://prove2.me/theorems/0df418a2-47a3-5a8a-80c2-239ddfe81c7b
-- title:
--   Chern Lin: glue Meas sum
-- statement:
--   The Chern Lin construction uses the glue Meas sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasChernIntegralLinearOfDensityEqSum.lean#L100-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasChernIntegralLinearOfDensityEqSum.lean#L100-L113

import Mathlib
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
import Definitions.hex_8a.hex_cb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GoodTopChernForm_2267a0f4d04ce5b1
import Definitions.hex_81.hex_7e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernWeilNumbers_7c26862b2cb28fa4
import Definitions.hex_25.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasChernIntegralOfEqMul
import Definitions.hex_ff.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicInvertibleFrameCoordinates
import Definitions.hex_2a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernDensityFrameIndepChartJacobianFactorStatement
import Definitions.hex_8e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableChernPolyTopDensityStatement
import Definitions.hex_d0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GluedChartDensityMeasureAddOfCompatibleOnStatement
import Definitions.hex_2e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasChernIntegralLinearOfDensityEqSum
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_DivisibleUnits_target
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry MvPolynomial GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open MeasureTheory Filter Topology
open scoped ENNReal Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernLin
variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {n : ℕ} {κ : Type}
  (e : κ → OpenPartialHomeomorph Y (V n)) (S : Set Y)
variable {e S}
variable [SecondCountableTopology Y]
variable (e)

theorem GlobalTheory.GoodMetric.ChernLin.glueMeas_sum {J : Type} (hd : ∀ i j, DifferentiableOn ℂ (e j ∘ (e i).symm) ((e i).target ∩ (e i).symm ⁻¹' (e j).source))
    (hcov : ∀ y, ∃ i, y ∈ (e i).source) (hS : MeasurableSet S) (s : Finset J) (ρ : J → κ → Y → ℝ≥0∞)
    (hc : ∀ j, Compat e S (ρ j)) (hm : ∀ j, Meas e S (ρ j)) :
    glueMeas e (fun i y => ∑ j ∈ s, ρ j i y) S = ∑ j ∈ s, glueMeas e (ρ j) S := by sorry
