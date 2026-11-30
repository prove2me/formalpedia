-- Prove2me | Theorems.hex_05.hex_3f.Thm_Formalism_FourierDecayAlt_TL_PT_lag
-- name    : Formalism.FourierDecayAlt.TL.PT.lag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:41:14.389635+00:00
-- url     : https://prove2.me/theorems/053f1baa-13e9-5c35-a574-1ed77ffa2336
-- title:
--   PT: lag
-- statement:
--   The PT construction uses the lag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BasicLift.lean#L59-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BasicLift.lean#L59-L84

import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Finset Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem Formalism.FourierDecayAlt.TL.PT.lag {d : ℕ} {f : ℂ → A} {c : A} (h : PT d f c) :
    c = ∑ s : Fin (d + 1), ((F7.lagCo (fun j : Fin (d + 1) => ((j : ℕ) : ℝ)) s : ℝ) : ℂ) • f ((s : ℕ) : ℂ) := by sorry
