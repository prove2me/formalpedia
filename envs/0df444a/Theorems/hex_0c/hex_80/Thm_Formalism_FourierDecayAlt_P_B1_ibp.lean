-- Prove2me | Theorems.hex_0c.hex_80.Thm_Formalism_FourierDecayAlt_P_B1_ibp
-- name    : Formalism.FourierDecayAlt.P.B1.ibp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T14:31:12.87294+00:00
-- url     : https://prove2.me/theorems/0c8048d6-28c5-4c87-aea1-c245ce2d87e9
-- title:
--   B1: ibp
-- statement:
--   The B1 construction uses the ibp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegralZeroFrequencyInvariant.lean#L171-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegralZeroFrequencyInvariant.lean#L171-L217

import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_dd.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralZeroFrequencyInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B1
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B

theorem Formalism.FourierDecayAlt.P.B1.ibp : RegIBP := by sorry
