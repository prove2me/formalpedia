-- Prove2me | Theorems.hex_29.hex_66.Thm_Formalism_FourierDecayAlt_P_S3dx6_fZ_inCC
-- name    : Formalism.FourierDecayAlt.P.S3dx6.fZ_inCC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:14:19.415645+00:00
-- url     : https://prove2.me/theorems/29662bc1-92b3-54a4-83fa-25b9f3e58a89
-- title:
--   S3dx6: f Z in CC
-- statement:
--   The S3dx6 construction uses the f Z in CC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasSgsPow.lean#L127-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasSgsPow.lean#L127-L150

import Definitions.hex_fc.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralAdjoint
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_14.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasSgsPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx6
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.S3dx6.fZ_inCC (hNI : NormInv) (b : ℝ) : B.InCC b 0 (fZ (k := k) (r := r) b) := by sorry
