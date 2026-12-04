-- Prove2me | Theorems.hex_16.hex_97.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdAlg_cont_zero
-- name    : Formalism.FourierDecayAlt.P.CutMP.TVCrdAlg.cont_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:45:47.256019+00:00
-- url     : https://prove2.me/theorems/16978fd9-6621-5dae-a111-e2d8a17bb190
-- title:
--   TVCrd Alg: cont zero
-- statement:
--   The TVCrd Alg construction uses the cont zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVCrdAlg.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapTodaVCrdAlg.lean#L14-L14

import Definitions.hex_db.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCut
import Definitions.hex_30.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrdAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TVCrdAlg
variable {R : Type*} [Ring R]

theorem Formalism.FourierDecayAlt.P.CutMP.TVCrdAlg.cont_zero (D e : ℕ → R) (a : ℕ) : cont D e a 0 = 1 := by sorry
