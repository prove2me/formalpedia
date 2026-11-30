-- Prove2me | Theorems.hex_35.hex_ea.Thm_LateralTheory_E_ProdAcycPf_prod_of
-- name    : LateralTheory.E.ProdAcycPf.prod_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:54:02.528821+00:00
-- url     : https://prove2.me/theorems/35eaa96c-b486-5846-abef-3aacf9024f30
-- title:
--   Prod Acyc Pf: prod of
-- statement:
--   The Prod Acyc Pf construction uses the prod of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProdAcycPf.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProdAcycPf.lean#L33-L43

import Definitions.hex_e1.hex_c5.Def_Development_EtaleCohomology_EtaleSheaves_QuotAcycCut
import Definitions.hex_3c.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ProdAcycPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ProdAcycPf

theorem LateralTheory.E.ProdAcycPf.prod_of (hB : Bin) : LateralTheory.E.QuotAcycCut.ProdAcyc := by sorry
