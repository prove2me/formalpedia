-- Prove2me | Theorems.hex_22.hex_11.Thm_GlobalTheory_FinPl_Comm_fpair_ne_zero
-- name    : GlobalTheory.FinPl.Comm.fpair_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:16:31.224519+00:00
-- url     : https://prove2.me/theorems/22111311-e46b-581f-85be-46e9ccb7191b
-- title:
--   Comm: fpair ne zero
-- statement:
--   The Comm construction uses the fpair ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceMatrixOfIsNonarchimedeanLocalField.lean#L221-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceMatrixOfIsNonarchimedeanLocalField.lean#L221-L316

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_b7.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IndicatorFunctionIdentity
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix IsLocalRing
open GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl GlobalTheory.IndefiniteRowSideFullHecke.IndicatorFunctionIdentity
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (InDual)
open scoped Pointwise Topology
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Comm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable [MeasurableSpace k] [BorelSpace k]
open Classical

theorem GlobalTheory.FinPl.Comm.fpair_ne_zero (χ : AddChar k Circle) (hχ : Continuous χ) (ε : k) (hε : ε = 1 ∨ ε = -1) (μ : Measure (n → k))
    [μ.IsAddHaarMeasure] (L : Submodule 𝒪[k] (n → k)) [L.IsLattice k] : fpair χ ε μ (vecInd L) (dualInd L) ≠ 0 := by sorry
