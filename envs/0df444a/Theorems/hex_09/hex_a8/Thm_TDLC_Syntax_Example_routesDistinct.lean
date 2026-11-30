-- Prove2me | Theorems.hex_09.hex_a8.Thm_TDLC_Syntax_Example_routesDistinct
-- name    : TDLC.Syntax.Example.routesDistinct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T04:27:06.089662+00:00
-- url     : https://prove2.me/theorems/09a8d78a-7704-55f9-82a8-8b64b2021465
-- title:
--   Example: routes Distinct
-- statement:
--   The Example construction uses the routes Distinct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/two-dimensional-lambda-calculus-lean/blob/7aa1f961347b19deab3718521627b98f14357bc7/Syntax.lean#L275-L278
-- source:
--   https://github.com/Arthur742Ramos/two-dimensional-lambda-calculus-lean/blob/7aa1f961347b19deab3718521627b98f14357bc7/Syntax.lean#L275-L278

import Definitions.hex_a2.hex_c5.Def_TDLC_Solution
import Definitions.hex_5e.hex_af.Def_TDLC_Syntax
set_option autoImplicit true
open TDLC TDLC.Syntax
open TDLC.Syntax.Example

theorem TDLC.Syntax.Example.routesDistinct : betaRoute ≠ etaRoute := by sorry
