-- Prove2me | Theorems.hex_04.hex_a1.Thm_GlobalTheory_Mem_Top_Bl_CloudRec_cloudBound_of
-- name    : GlobalTheory.Mem.Top.Bl.CloudRec.cloudBound_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T08:30:54.69466+00:00
-- url     : https://prove2.me/theorems/04a1676a-77ea-5dfc-bbb5-34ef2d789ae5
-- title:
--   Cloud Rec: cloud Bound of
-- statement:
--   The Cloud Rec construction uses the cloud Bound of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnChoiceCloudBoundLeExplicit.lean#L174-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnChoiceCloudBoundLeExplicit.lean#L174-L242

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_6f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MtOfFactors
import Definitions.hex_4a.hex_bf.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ComparisonZeroEmbedding
import Definitions.hex_b0.hex_fc.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EntPlNonempty
import Definitions.hex_e4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnChoicesKernelDatumAdaptedBasesStatement
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeLayerTrueColumnsParametersFreeStatement
import Definitions.hex_a3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelsKernelDataAtServedPlaceStatement
import Definitions.hex_97.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparisonStatement
import Definitions.hex_d4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScaleStatement
import Definitions.hex_82.hex_ac.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_WLeWjOne
import Definitions.hex_4f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnChoiceCloudBoundLeExplicit
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Df NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.CloudRec

theorem GlobalTheory.Mem.Top.Bl.CloudRec.cloudBound_of (D : D7) (Δ : ℕ) (hD1 : 1 ≤ Δ)
    (hmid : ∀ (u : D.what₂.Word) (τ : D.what₂.Tau) (i : Fin D.R.k), 1 ≤ i.1 → i.1 + 1 < D.R.k →
      3 * (Δ : ℝ) - 1 / 2 ≤ (((D.hcW u τ).u i : ℚ) : ℝ) ∧ (((D.hcW u τ).u i : ℚ) : ℝ) ≤ 4 * (D.R.k : ℝ) * Δ)
    (hoff : ∀ (u : D.what₂.Word) (τ : D.what₂.Tau) (hk : 0 < D.R.k),
      ((D.eTau τ : D.R.Psi) : D.R.GG) ∉ D.host.topPlaces →
      (((D.hcW u τ).u ⟨0, hk⟩ : ℚ) : ℝ) = ((D.R.k - 2 : ℕ) : ℝ) * (4 * (Δ : ℝ)) + (D.R.k : ℝ) * (4 * (Δ : ℝ)) + 1 / 2 ∧
      (((D.hcW u τ).u ⟨D.R.k - 1, by omega⟩ : ℚ) : ℝ) = -1 / 2)
    (hfill : ∀ (u : D.what₂.Word) (τ : D.what₂.Tau) (hm : 0 < D.R.m),
      16 * (D.R.k : ℝ) * Δ + ((D.R.k : ℝ) + D.R.t + 1) / 2 + 1 ≤ (((D.hcW u τ).e ⟨0, hm⟩ : ℚ) : ℝ))
    (u : D.what₂.Word) : Formalism.L2.G.CloudBound D u (16 * D.R.k * Δ) := by sorry
