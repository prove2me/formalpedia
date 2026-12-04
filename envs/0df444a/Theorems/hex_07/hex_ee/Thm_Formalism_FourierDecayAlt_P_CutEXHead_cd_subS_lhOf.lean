-- Prove2me | Theorems.hex_07.hex_ee.Thm_Formalism_FourierDecayAlt_P_CutEXHead_cd_subS_lhOf
-- name    : Formalism.FourierDecayAlt.P.CutEXHead.cd_subS_lhOf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:09:46.133492+00:00
-- url     : https://prove2.me/theorems/07ee6f3f-8b8b-5bc5-959a-e11761607f1a
-- title:
--   Cut EXHead: cd sub S lh Of
-- statement:
--   The Cut EXHead construction uses the cd sub S lh Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXHeadFam.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXHeadFam.lean#L27-L33

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_3b.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHBPts
import Definitions.hex_09.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwoDiagonalZeroSize
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_c2.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXHeadFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXHead

theorem Formalism.FourierDecayAlt.P.CutEXHead.cd_subS_lhOf {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    ContDiff ℝ ∞ (fun v : U.LW σ → ℂ => U.subS (LeftFubiniLemmas.lhOf σ v)) := by sorry
