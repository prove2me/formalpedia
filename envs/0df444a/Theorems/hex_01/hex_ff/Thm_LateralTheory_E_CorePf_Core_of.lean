-- Prove2me | Theorems.hex_01.hex_ff.Thm_LateralTheory_E_CorePf_Core_of
-- name    : LateralTheory.E.CorePf.Core_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:03:57.667152+00:00
-- url     : https://prove2.me/theorems/01ff4580-457f-5ed5-9c4e-80d960cad774
-- title:
--   Core Pf: Core of
-- statement:
--   The Core Pf construction uses the Core of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CorePf.lean#L27-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CorePf.lean#L27-L44

import Definitions.hex_a6.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_ChowGraphCut
import Definitions.hex_7c.hex_1e.Def_Development_EtaleCohomology_EtaleSheaves_CorePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.ChowLCut LateralTheory.E.ChowGraphCut
open LateralTheory LateralTheory.E LateralTheory.E.CorePf

theorem LateralTheory.E.CorePf.Core_of (hI : ImageClosed) : Core := by sorry
