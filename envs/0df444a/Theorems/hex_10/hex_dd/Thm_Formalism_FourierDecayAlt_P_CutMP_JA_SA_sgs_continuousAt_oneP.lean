-- Prove2me | Theorems.hex_10.hex_dd.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_sgs_continuousAt_oneP
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.sgs_continuousAt_oneP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:53:29.961097+00:00
-- url     : https://prove2.me/theorems/10dd5a2d-040c-5726-9422-7b54aebb1eaa
-- title:
--   SA: sgs continuous At one P
-- statement:
--   The SA construction uses the sgs continuous At one P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLACAsm.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLACAsm.lean#L17-L33

import Definitions.hex_f6.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACCut
import Definitions.hex_56.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter
open Formalism.FourierDecayAlt
open Formalism.REAL Formalism.QuantumDeterminants
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.sgs_continuousAt_oneP {k r : ℕ} (g : B.Mat k r) :
    ContinuousAt (fun p : B.SS k r => B.sgs p g) oneP := by sorry
