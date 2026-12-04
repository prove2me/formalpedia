-- Prove2me | Theorems.hex_0e.hex_18.Thm_GlobalTheory_Mem_WeilSwap_swapRep_apply
-- name    : GlobalTheory.Mem.WeilSwap.swapRep_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:14:35.687484+00:00
-- url     : https://prove2.me/theorems/0e18dce8-19f1-50ba-8d79-a8f3fa5730e4
-- title:
--   Weil Swap: swap Rep apply
-- statement:
--   The Weil Swap construction uses the swap Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsWeilOnSwap.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsWeilOnSwap.lean#L40-L42

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_c9.hex_a8.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsJunkLiftNotVanishing
import Definitions.hex_a9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsAddHaarMeasureIsAddFundamentalDomainPrei
import Definitions.hex_a5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsWeilOnSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.Mem.Th GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.WeilSwap
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilTieCheck
variable {D : D7}

theorem GlobalTheory.Mem.WeilSwap.swapRep_apply {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D} (hne : V.rank ≠ W.rank)
    (om : GA D V × GA D W →* Module.End ℂ (ThS ψ V W)) (h : GA D W) (g : GA D V) (Φ : ThS ψ W V) :
    swapRep hne om (h, g) Φ = trEquiv ψ hne (om (g, h) ((trEquiv ψ hne).symm Φ)) := by sorry
