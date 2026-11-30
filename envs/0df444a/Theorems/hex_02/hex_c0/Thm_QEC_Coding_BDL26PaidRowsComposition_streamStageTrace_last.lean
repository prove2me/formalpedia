-- Prove2me | Theorems.hex_02.hex_c0.Thm_QEC_Coding_BDL26PaidRowsComposition_streamStageTrace_last
-- name    : QEC.Coding.BDL26PaidRowsComposition.streamStageTrace_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T04:01:12.498216+00:00
-- url     : https://prove2.me/theorems/02c0fb97-eff5-4799-b436-449e9cd6e067
-- title:
--   BDL26 Paid Rows Composition: stream Stage Trace last
-- statement:
--   The BDL26 Paid Rows Composition construction uses the stream Stage Trace last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/PaidRowsComposition.lean#L653-L691
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/PaidRowsComposition.lean#L653-L691

import Definitions.hex_76.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ReplacementMaterialization
import Definitions.hex_77.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_IncomingRowsExecution
import Definitions.hex_78.hex_5f.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentCost
import Definitions.hex_37.hex_eb.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_PaidRowsComposition
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26PaidRowsComposition
open Classical MeasureTheory
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RandomPerturbation BDL26FiniteEmbeddingExperiment
open BDL26ReplacementMaterialization BDL26IncomingRowsExecution
open BDL26RandomPhysicalLocality
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators

theorem QEC.Coding.BDL26PaidRowsComposition.streamStageTrace_last {L : ℝ} (p : GeometricParameters L) (n : ℕ)
    (omega : BDL26CountableEmbeddingExperiment.Omega p) :
    streamStageTrace p n omega = stageTrace p (n+1) (Fin.last n)
      (BDL26CountableEmbeddingExperiment.truncate p (n+1) omega) := by sorry
