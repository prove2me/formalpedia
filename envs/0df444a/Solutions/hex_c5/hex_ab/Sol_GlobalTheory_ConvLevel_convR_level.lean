-- Prove2me | solution 1 for GlobalTheory.ConvLevel.convR_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:47:57.568745+00:00
-- url     : https://prove2.me/submissions/d9b1d349-75fa-4955-9a56-aa58973419c2

import Mathlib
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_10.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousIntegralInvMulOfLocallyIntegrable
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_b1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcGASmoothAndRderMem
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousSetIntegralConstTermOn
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConvolutionRightInvariantOpen
import Theorems.hex_ce.hex_74.Thm_GlobalTheory_ConvLevel_ccGA_leftInv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_aa.hex_52.Thm_GlobalTheory_AutomorphicL2Unitary_convR_eq
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory Set Filter NumberField
open scoped Topology ContDiff TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConvLevel
namespace GlobalTheory.ConvLevel
theorem _root_.solution : ∀ {D : D7} {V : HSp D} (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {f : GA D V → ℂ}, f ∈ GlobalTheory.Orb.CcGA V → ∃ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) ∧ ∀ F : GlobalTheory.AutomorphicL2Unitary.DividedPowerChartLift V μ, ∀ k ∈ U, k ∈ GfC V → ∀ g, GlobalTheory.AutomorphicL2Unitary.convR μ f (GlobalTheory.AutomorphicL2Unitary.lift (GQ V) F) (g * k) = GlobalTheory.AutomorphicL2Unitary.convR μ f (GlobalTheory.AutomorphicL2Unitary.lift (GQ V) F) g := by
  intro D V μ _ _ f hf
  obtain ⟨U, hU, e⟩ := ccGA_leftInv hf
  refine ⟨U, hU, fun F k hk hk' g => ?_⟩
  rw [GlobalTheory.AutomorphicL2Unitary.convR_eq, GlobalTheory.AutomorphicL2Unitary.convR_eq]
  congr 1
  funext y
  rw [mul_inv_rev, mul_assoc, e _ (U.inv_mem hk) ((GfC V).inv_mem hk')]
end GlobalTheory.ConvLevel
