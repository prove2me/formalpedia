-- Prove2me | Theorems.hex_07.hex_d9.Thm_LateralTheory_E_NormPf_AffPf_affAIC
-- name    : LateralTheory.E.NormPf.AffPf.affAIC
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:05:25.346589+00:00
-- url     : https://prove2.me/theorems/07d9a61d-bf87-5d6a-b3a9-9ce1e7a4d135
-- title:
--   Aff Pf: aff AIC
-- statement:
--   The Aff Pf construction uses the aff AIC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization/AicSubsingleton.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization/AicSubsingleton.lean#L54-L58

import Definitions.hex_97.hex_ce.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_NormAICOf
import Definitions.hex_91.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_AicSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.NormPf LateralTheory.E.NormPf.AffPf

theorem LateralTheory.E.NormPf.AffPf.affAIC : AICPf.AffAIC := by sorry
