-- Prove2me | Theorems.hex_28.hex_ac.Thm_GlobalTheory_FockCompare_RealChart_comp_tmul
-- name    : GlobalTheory.FockCompare.RealChart.comp_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:22:07.57195+00:00
-- url     : https://prove2.me/theorems/28ac73cf-4b6a-5abd-aa4e-4f02b21df45b
-- title:
--   Real Chart: comp tmul
-- statement:
--   The Real Chart construction uses the comp tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsIsArchimedeanAdeleChartOfRealChart.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsIsArchimedeanAdeleChartOfRealChart.lean#L95-L97

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FockCompare GlobalTheory.FockCompare.RealChart
variable {D : D7} {θ : InfFam D}

theorem GlobalTheory.FockCompare.RealChart.comp_tmul (hθ : IsInfFam θ) (τ : D.what₂.Tau) (a : Ainf D.host.F) (y : D.host.E) :
    θ τ (a ⊗ₜ[D.host.F] y) = θ τ (a ⊗ₜ[D.host.F] (1 : D.host.E)) * tauE D τ y := by sorry
