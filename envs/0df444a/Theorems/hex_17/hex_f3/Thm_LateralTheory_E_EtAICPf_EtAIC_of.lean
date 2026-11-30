-- Prove2me | Theorems.hex_17.hex_f3.Thm_LateralTheory_E_EtAICPf_EtAIC_of
-- name    : LateralTheory.E.EtAICPf.EtAIC_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:53:09.995136+00:00
-- url     : https://prove2.me/theorems/17f32832-9e3f-544a-a11b-65a46fc8c6d3
-- title:
--   Et AICPf: Et AIC of
-- statement:
--   The Et AICPf construction uses the Et AIC of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtAICPf.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtAICPf.lean#L14-L21

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_b2.hex_c0.Def_Development_EtaleCohomology_EtaleSheaves_EtAICPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.EtAICPf

theorem LateralTheory.E.EtAICPf.EtAIC_of (hS : Split) (hD : DomOpen) : LateralTheory.E.t_E1Cut.EtAIC := by sorry
