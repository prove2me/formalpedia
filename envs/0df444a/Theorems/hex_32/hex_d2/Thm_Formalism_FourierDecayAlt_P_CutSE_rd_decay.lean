-- Prove2me | Theorems.hex_32.hex_d2.Thm_Formalism_FourierDecayAlt_P_CutSE_rd_decay
-- name    : Formalism.FourierDecayAlt.P.CutSE.rd_decay
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:22:16.73923+00:00
-- url     : https://prove2.me/theorems/32d209ac-ad04-5929-acd1-07cd855f450a
-- title:
--   Cut SE: rd decay
-- statement:
--   The Cut SE construction uses the rd decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDAsm.lean#L48-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDAsm.lean#L48-L73

import Definitions.hex_63.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE_RDWave
import Definitions.hex_74.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDBeta
import Definitions.hex_b3.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDBdd
import Definitions.hex_ce.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.CutSE.rd_decay (hI : RDIdent) : RDHyp fun k r Wp Wq _ _ _ _ _ _ D =>
    ∀ (F F' : B.Mat k r → (Wq →L[ℂ] Wp)), NiceAll D F → NiceAll D F' → ∀ n : ℕ,
      ∃ C : ℝ, ∀ s : ℂ, ‖B.beta D (wvG D.z D.z' s F) F'‖ ≤ C * (1 + ‖s‖) ^ (-((n : ℝ) + 3)) := by sorry
