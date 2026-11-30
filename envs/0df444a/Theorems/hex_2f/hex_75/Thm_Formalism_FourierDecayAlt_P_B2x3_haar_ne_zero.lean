-- Prove2me | Theorems.hex_2f.hex_75.Thm_Formalism_FourierDecayAlt_P_B2x3_haar_ne_zero
-- name    : Formalism.FourierDecayAlt.P.B2x3.haar_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T14:54:45.39291+00:00
-- url     : https://prove2.me/theorems/2f75f6d7-974f-43c9-a7db-f240be3048bd
-- title:
--   B2x3: haar ne zero
-- statement:
--   The B2x3 construction uses the haar ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OppositeWeylSubgroupClosed.lean#L124-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OppositeWeylSubgroupClosed.lean#L124-L129

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B2x3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2

theorem Formalism.FourierDecayAlt.P.B2x3.haar_ne_zero {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [MeasurableSpace Γ]
    (m : Measure Γ) [m.IsOpenPosMeasure] : m ≠ 0 := by sorry
