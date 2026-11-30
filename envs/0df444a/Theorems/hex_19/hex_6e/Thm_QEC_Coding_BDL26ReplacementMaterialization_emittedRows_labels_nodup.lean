-- Prove2me | Theorems.hex_19.hex_6e.Thm_QEC_Coding_BDL26ReplacementMaterialization_emittedRows_labels_nodup
-- name    : QEC.Coding.BDL26ReplacementMaterialization.emittedRows_labels_nodup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T06:46:11.399194+00:00
-- url     : https://prove2.me/theorems/196eb283-74e0-45c2-b1ae-96e983b9c939
-- title:
--   BDL26 Replacement Materialization: emitted Rows labels nodup
-- statement:
--   The BDL26 Replacement Materialization construction uses the emitted Rows labels nodup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/ReplacementMaterialization.lean#L444-L447
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/ReplacementMaterialization.lean#L444-L447

import Definitions.hex_1a.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FiniteExperimentCost
import Definitions.hex_51.hex_9c.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountableExperimentGeometry
import Definitions.hex_76.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ReplacementMaterialization
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26ReplacementMaterialization
open Classical MeasureTheory
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26ReplacementEmbedding
open BDL26RXLocalReplacement BDL26RandomPerturbation BDL26FiniteEmbeddingExperiment
open BDL26RandomPhysicalLocality BDL26BoundedValence BDL26TannerLocalRegularity
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open scoped ENNReal BigOperators

theorem QEC.Coding.BDL26ReplacementMaterialization.emittedRows_labels_nodup {L : ℝ} (p : GeometricParameters L) (n : ℕ)
    (J : StageMaps p n) (T : StageTables p n) : ((emittedRows p n J T).map Prod.fst).Nodup := by sorry
