-- Prove2me | Theorems.hex_13.hex_0f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_Desc_lev_r
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc.lev_r
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:54:23.320387+00:00
-- url     : https://prove2.me/theorems/130f1ae0-f142-5e30-9312-402472ff38fa
-- title:
--   Desc: lev r
-- statement:
--   The Desc construction uses the lev r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SelfAdjointDescentHolds.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SelfAdjointDescentHolds.lean#L23-L23

import Definitions.hex_4d.hex_58.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecDesc
import Definitions.hex_56.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SelfAdjointDescentHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc
open Formalism.FourierDecayAlt.P.Qx4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.Desc.lev_r : lev r r = Fin.last r := by sorry
