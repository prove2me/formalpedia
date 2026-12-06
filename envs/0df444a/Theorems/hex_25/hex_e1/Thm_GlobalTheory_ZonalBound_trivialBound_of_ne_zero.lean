-- Prove2me | Theorems.hex_25.hex_e1.Thm_GlobalTheory_ZonalBound_trivialBound_of_ne_zero
-- name    : GlobalTheory.ZonalBound.trivialBound_of_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:49:35.89773+00:00
-- url     : https://prove2.me/theorems/25e13154-0b52-53d5-ba31-135a147c072c
-- title:
--   Zonal Bound: trivial Bound of ne zero
-- statement:
--   The Zonal Bound construction uses the trivial Bound of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SatakeTrivialBoundOfBoundedZonalSphericalUnitary.lean#L38-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SatakeTrivialBoundOfBoundedZonalSphericalUnitary.lean#L38-L70

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TrivialParameterBound
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_2e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumUnramifiedZetaSumUnitaryInert
import Definitions.hex_9a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GradedSeriesMulNeZero
import Definitions.hex_64.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralRightInvariantEqSumOpenSubgroupCosetsStatement
import Definitions.hex_26.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SummableNormCosetOutStatement
import Definitions.hex_16.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SphericalDoublingSectionGraphDiagonalEqStatement
import Definitions.hex_09.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeTrivialBoundOfBoundedZonalSphericalUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.PRep
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke ordL)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
open GlobalTheory.LFun (toCompl locMat locChar IsSplitChart IsInertChart IsFrameAt KGL IsSatVecGL IsSatVecU eulerFac UnrAt LvTw dv Fam)
noncomputable section
open GlobalTheory GlobalTheory.ZonalBound

theorem GlobalTheory.ZonalBound.trivialBound_of_ne_zero {q n : ℕ} (hq : 1 ≤ q) (β : Fin (n / 2) → ℂˣ)
    (h : ∀ i, ∀ X : ℂ, ‖X‖ < ((q : ℝ) ^ (2 * (n - 1)))⁻¹ →
      1 - (q : ℂ) ^ (n - 1) * X * (β i : ℂ) ≠ 0 ∧ 1 - (q : ℂ) ^ (n - 1) * X / (β i : ℂ) ≠ 0) :
    GlobalTheory.IndefiniteRowSideFullHecke.TrivialParameterBound.TrivialBound q n β := by sorry
