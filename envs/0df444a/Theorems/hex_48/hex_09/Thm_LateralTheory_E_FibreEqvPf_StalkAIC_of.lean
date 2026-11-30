-- Prove2me | Theorems.hex_48.hex_09.Thm_LateralTheory_E_FibreEqvPf_StalkAIC_of
-- name    : LateralTheory.E.FibreEqvPf.StalkAIC_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:31:16.143452+00:00
-- url     : https://prove2.me/theorems/48096c70-5dd1-57e8-8472-c9dabf7c2b68
-- title:
--   Fibre Eqv Pf: Stalk AIC of
-- statement:
--   The Fibre Eqv Pf construction uses the Stalk AIC of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibreEqvPf.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibreEqvPf.lean#L106-L109

import Definitions.hex_0a.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_FibStalkPf
import Definitions.hex_57.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_FibreEqvPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.FibPf LateralTheory.E.FibClosedPf LateralTheory.E.FibStalkPf
open LateralTheory LateralTheory.E LateralTheory.E.FibreEqvPf

theorem LateralTheory.E.FibreEqvPf.StalkAIC_of (h1 : StalkAICRing) (h2 : SpecAIC) : StalkAIC := by sorry
