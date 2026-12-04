-- Prove2me | Theorems.hex_0e.hex_07.Thm_Formalism_FourierDecayAlt_P_GTRRSecH_exp_add_I
-- name    : Formalism.FourierDecayAlt.P.GTRRSecH.exp_add_I
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:16:48.586493+00:00
-- url     : https://prove2.me/theorems/0e07e637-f012-5c47-b673-07bec7686334
-- title:
--   GTRRSec H: exp add I
-- statement:
--   The GTRRSec H construction uses the exp add I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRSec.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRSec.lean#L91-L95

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_69.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GTRRSecH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.GTRRSecH.exp_add_I (φ ψ : ℝ) : Complex.exp (((φ + ψ : ℝ) : ℂ) * Complex.I) =
    Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((ψ : ℂ) * Complex.I) := by sorry
