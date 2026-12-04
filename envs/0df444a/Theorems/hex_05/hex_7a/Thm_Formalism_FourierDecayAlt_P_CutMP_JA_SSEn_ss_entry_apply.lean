-- Prove2me | Theorems.hex_05.hex_7a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSEn_ss_entry_apply
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSEn.ss_entry_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:18:10.030603+00:00
-- url     : https://prove2.me/theorems/057a846b-27ce-5134-8c4e-cd53efe499d1
-- title:
--   SSEn: ss entry apply
-- statement:
--   The SSEn construction uses the ss entry apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSEntry.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSEntry.lean#L18-L25

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_66.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCore
import Definitions.hex_19.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSLMat
import Definitions.hex_de.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSEn

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSEn.ss_entry_apply (P : M.Par) (l : ℕ) (ρ π' : M.Ty P) (f : MA.SmQ P.r P.TT) (q : MA.Qp P.r P.TT) :
    Subtype.val ((MA.SS P (MA.DQ P) l ρ π').1 f) q =
      (if M.Up P l π' ρ then ((Real.sqrt (M.Nrm P l π') : ℝ) : ℂ) else 0) * (f : MA.Qp P.r P.TT → ℂ) q := by sorry
