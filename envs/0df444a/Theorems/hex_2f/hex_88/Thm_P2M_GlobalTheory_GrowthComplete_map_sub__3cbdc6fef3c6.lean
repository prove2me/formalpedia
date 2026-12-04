-- Prove2me | Theorems.hex_2f.hex_88.Thm_P2M_GlobalTheory_GrowthComplete_map_sub__3cbdc6fef3c6
-- name    : P2M_GlobalTheory_GrowthComplete_map_sub__3cbdc6fef3c6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:25:13.043293+00:00
-- url     : https://prove2.me/theorems/2f88f2f6-3f0b-54d8-bfca-2c6deb3f5932
-- title:
--   P2 M Global Theory Growth Complete map sub  3cbdc6fef3c6: P2 M Global Theory Growth Complete map sub  3cbdc6fef3c6
-- statement:
--   The P2 M Global Theory Growth Complete map sub  3cbdc6fef3c6 construction uses the P2 M Global Theory Growth Complete map sub  3cbdc6fef3c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GrowthSobolevCauchyTendstoSmoothLimit.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GrowthSobolevCauchyTendstoSmoothLimit.lean#L87-L91

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_63.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RWordRTrAdelic
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspFunctionClosedUnderOperations
import Definitions.hex_1c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GrowthSobolevCauchyTendstoSmoothLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Grow GlobalTheory.Mem.AutSpace GlobalTheory.Size Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.GrowthComplete
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {V : HSp D} {N : ℕ} {ψ : ℕ → GA D V → ℂ} {f : GA D V → ℂ}

theorem P2M_GlobalTheory_GrowthComplete_map_sub__3cbdc6fef3c6 {T : (GA D V → ℂ) → GA D V → ℂ} (hT : LinOnSm θ V T) {φ φ' : GA D V → ℂ} (h : φ ∈ SmFun θ V)
    (h' : φ' ∈ SmFun θ V) : T (φ - φ') = T φ - T φ' := by sorry

alias «GlobalTheory».«GrowthComplete».«map_sub'» := P2M_GlobalTheory_GrowthComplete_map_sub__3cbdc6fef3c6
