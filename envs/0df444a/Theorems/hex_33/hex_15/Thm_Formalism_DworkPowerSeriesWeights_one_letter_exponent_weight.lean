-- Prove2me | Theorems.hex_33.hex_15.Thm_Formalism_DworkPowerSeriesWeights_one_letter_exponent_weight
-- name    : Formalism.DworkPowerSeriesWeights.one_letter_exponent_weight
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:59:56.044986+00:00
-- url     : https://prove2.me/theorems/3315b302-f145-4abf-8f55-62fd52401b37
-- title:
--   Dwork Power Series Weights: one letter exponent weight
-- statement:
--   The Dwork Power Series Weights construction uses the one letter exponent weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/WeightsAddOverOrbitFamily.lean#L13-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/WeightsAddOverOrbitFamily.lean#L13-L101

import Definitions.hex_5b.hex_35.Def_Formalism_GaussJetBounds_StatementR
import Definitions.hex_b0.hex_51.Def_Formalism_GaussJetBounds_GaussJetProofs_WeightsAddOverOrbitsLogLoss
import Definitions.hex_3d.hex_af.Def_Formalism_GaussJetBounds_GaussJetProofs_WeightsAddOverOrbitFamily
import Theorems.hex_86.hex_b0.Thm_P2M_UpperTheory_Reformulated_B_Qi22_homW_prod__0e07eaea3260
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u v w
open Formalism Formalism.DworkPowerSeriesWeights
open Formalism.IncomingBounds

theorem Formalism.DworkPowerSeriesWeights.one_letter_exponent_weight : OneLetterWt.{u, v} := by sorry
