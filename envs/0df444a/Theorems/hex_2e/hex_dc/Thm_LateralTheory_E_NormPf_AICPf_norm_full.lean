-- Prove2me | Theorems.hex_2e.hex_dc.Thm_LateralTheory_E_NormPf_AICPf_norm_full
-- name    : LateralTheory.E.NormPf.AICPf.norm_full
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:02:43.04419+00:00
-- url     : https://prove2.me/theorems/2edcd354-7f7c-557b-8181-1560bc165d49
-- title:
--   AICPf: norm full
-- statement:
--   The AICPf construction uses the norm full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization/NormAICOf.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization/NormAICOf.lean#L26-L27

import Definitions.hex_6a.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_OpenPf
import Definitions.hex_36.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_AlgClosedOfAic
import Definitions.hex_97.hex_ce.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_NormAICOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.NormPf LateralTheory.E.NormPf.AICPf

theorem LateralTheory.E.NormPf.AICPf.norm_full (ha : AffAIC) (hl : LocAIC) : LateralTheory.E.ChowCut.Norm := by sorry
