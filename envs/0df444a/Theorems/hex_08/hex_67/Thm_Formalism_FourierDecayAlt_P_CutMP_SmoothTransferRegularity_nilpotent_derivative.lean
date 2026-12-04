-- Prove2me | Theorems.hex_08.hex_67.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_nilpotent_derivative
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.nilpotent_derivative
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:50:09.34982+00:00
-- url     : https://prove2.me/theorems/0867e556-1f79-5853-9053-bfd0ab8e7ced
-- title:
--   Smooth Transfer Regularity: nilpotent derivative
-- statement:
--   The Smooth Transfer Regularity construction uses the nilpotent derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NilpotentDerivative.lean#L41-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NilpotentDerivative.lean#L41-L58

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_6b.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NilpotentDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.nilpotent_derivative : NDiff := by sorry
