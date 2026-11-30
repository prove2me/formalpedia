-- Prove2me | Theorems.hex_41.hex_df.Thm_GlobalTheory_NearMeas_nearAbs_measurable_and_split
-- name    : GlobalTheory.NearMeas.nearAbs_measurable_and_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:56:28.23188+00:00
-- url     : https://prove2.me/theorems/41df877f-1025-5173-b2f4-14cd5d33223c
-- title:
--   Near Meas: near Abs measurable and split
-- statement:
--   The Near Meas construction uses the near Abs measurable and split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NearAbsMeasurableAndSplit.lean#L67-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NearAbsMeasurableAndSplit.lean#L67-L120

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_eb.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_NearNonzeroTerms
import Definitions.hex_6c.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_FarTermSum
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_f1.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsAutIdemElementary
import Definitions.hex_98.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LogSingularValuesEuclidNormCartanProperties
import Definitions.hex_49.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearAbsMeasurableAndSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ContDiff ENNReal
open GlobalTheory GlobalTheory.NearMeas

theorem GlobalTheory.NearMeas.nearAbs_measurable_and_split : ∀ (B : RowsAut) (d : InfinitePlace B.I.F → ℝ), IsDSData B d → Measurable (GlobalTheory.IndefiniteRowSideFullHecke.NearNonzeroTerms.nearAbs B d) ∧ ∀ x : B.I.GA, Summable (fun γ : B.I.GFset => ‖phe B d (x⁻¹ * γ.1 * x)‖) → ENNReal.ofReal ‖kern B.I (phe B d) x x - phe B d 1‖ ≤ GlobalTheory.IndefiniteRowSideFullHecke.NearNonzeroTerms.nearAbs B d x + GlobalTheory.IndefiniteRowSideFullHecke.FarTermsModerate.farSum B d x := by sorry
