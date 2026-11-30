-- Prove2me | Theorems.hex_2b.hex_98.Thm_Formalism_FourierDecayAlt_P_compact_conjugation_of_uniqueness
-- name    : Formalism.FourierDecayAlt.P.compact_conjugation_of_uniqueness
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T11:30:20.166529+00:00
-- url     : https://prove2.me/theorems/2b9887f9-8e36-5145-bd1a-c987d16b31f2
-- title:
--   P: compact conjugation of uniqueness
-- statement:
--   The P construction uses the compact conjugation of uniqueness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ConjugationContinuousOnInvertible.lean#L279-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ConjugationContinuousOnInvertible.lean#L279-L279

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_af.hex_a5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlochKatoDuality
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.REAL
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.compact_conjugation_of_uniqueness : Formalism.FourierDecayAlt.B2.CompactConjFromUnique := by sorry
