-- Prove2me | Theorems.hex_07.hex_09.Thm_QEC_Coding_BDL26CanonicalRootWitnessCounterexample_exists_actual_original_root_witness_not_boundary
-- name    : QEC.Coding.BDL26CanonicalRootWitnessCounterexample.exists_actual_original_root_witness_not_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T06:19:00.557898+00:00
-- url     : https://prove2.me/theorems/07095421-3591-4c17-9578-3ab0ea957b8e
-- title:
--   BDL26 Canonical Root Witness Counterexample: exists actual original root witness not boundary
-- statement:
--   Uniform in every OddScale. The input is an actual valid Syndrome and the
--   history is the real canonical history stopping at C2. No logical-instability
--   premise or claim is added, and no change to the frozen ALL contract is made.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/CanonicalRootWitnessCounterexample.lean#L1804-L1811
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/CanonicalRootWitnessCounterexample.lean#L1804-L1811

import Definitions.hex_65.hex_47.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalHistoryMarks
import Definitions.hex_44.hex_1b.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformIsolation
import Definitions.hex_44.hex_51.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalRootWitnessCounterexample
set_option autoImplicit false
attribute [local irreducible] QEC.Coding.BDL26CanonicalHistoryMarks.rootComponent
open QEC QEC.Coding QEC.Coding.BDL26CanonicalRootWitnessCounterexample
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26TannerLocalRegularity BDL26RZLocalReplacement
open BDL26RXDecoderAdapter BDL26RZDecoderAdapter BDL26ReplacementSupport
open BDL26OwnerIncidenceMasks MultiscaleDecoder
open RXCoarseGraining RXCoarseGrainingData
open scoped Classical BigOperators
noncomputable section
open BDL26RZMap1CoordinateBridge BDL26ReplacementCochainMaps
open BDL26RXLocalReplacement BDL26RXStagedRestriction

theorem QEC.Coding.BDL26CanonicalRootWitnessCounterexample.exists_actual_original_root_witness_not_boundary (S : OddScale) :
    ∃ sigma : (indexedFamily S 4).Syndrome (4 : LevelIndex 4),
      (BDL26CanonicalHistoryMarks.baseInput S 2 sigma).val ≠ 0 ∧
      topWitness S sigma ∉
        LinearMap.range ((indexedFamily S 4).coboundary1 (4 : LevelIndex 4)) := by sorry
