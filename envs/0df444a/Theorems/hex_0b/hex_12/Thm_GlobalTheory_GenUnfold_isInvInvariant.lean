-- Prove2me | Theorems.hex_0b.hex_12.Thm_GlobalTheory_GenUnfold_isInvInvariant
-- name    : GlobalTheory.GenUnfold.isInvInvariant
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:56:16.375802+00:00
-- url     : https://prove2.me/theorems/0b12f4d6-2767-4c44-b6ff-d0c7a6f4089b
-- title:
--   Gen Unfold: is Inv Invariant
-- statement:
--   The Gen Unfold construction uses the is Inv Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeftQuotientCovolumeWithDensityUnfoldSubgroup.lean#L55-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeftQuotientCovolumeWithDensityUnfoldSubgroup.lean#L55-L87

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_72.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsStrictMeasurableFundamentalSetOfDiscrete
import Definitions.hex_dd.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityUnfoldSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.GenUnfold

theorem GlobalTheory.GenUnfold.isInvInvariant {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] : μ.IsInvInvariant := by sorry
