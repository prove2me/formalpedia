-- Prove2me | Theorems.hex_21.hex_c6.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_capacity_adjoint_integral_scalar
-- name    : Formalism.FourierDecayAlt.P.CutMP.ER.capacity_adjoint_integral_scalar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:34:23.215163+00:00
-- url     : https://prove2.me/theorems/21c660ef-b726-533e-abd2-3667435be4b0
-- title:
--   ER: capacity adjoint integral scalar
-- statement:
--   The ER construction uses the capacity adjoint integral scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERCapAdjAsm.lean#L107-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutERCapAdjAsm.lean#L107-L184

import Definitions.hex_0d.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjSCut
import Definitions.hex_1f.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjFrom
import Definitions.hex_1f.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCapAdjAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.ER.capacity_adjoint_integral_scalar : CapAdjIntOfScalar := by sorry
