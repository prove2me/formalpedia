-- Prove2me | Theorems.hex_0e.hex_bc.Thm_GlobalTheory_BesselGap_emb_ne
-- name    : GlobalTheory.BesselGap.emb_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:31:10.131245+00:00
-- url     : https://prove2.me/theorems/0ebc228f-cb3a-501b-be57-42271af433a7
-- title:
--   Bessel Gap: emb ne
-- statement:
--   The Bessel Gap construction uses the emb ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/BesselPeriodPositionOneEqZero.lean#L37-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/BesselPeriodPositionOneEqZero.lean#L37-L61

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_cc.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BesselPeriodPositionOneEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory GlobalTheory.BesselGap
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.BesselGap.emb_ne (X : ThetaX D) (t j : ℕ) (hj : j < D.R.m) :
    (⟨X.Xs t j, X.Ys t j, emb X t j⟩ : Tri D) ≠ tri0 D := by sorry
