-- Prove2me | Theorems.hex_00.hex_b9.Thm_LateralTheory_E_AffinePf_Affine_of
-- name    : LateralTheory.E.AffinePf.Affine_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:42:16.901151+00:00
-- url     : https://prove2.me/theorems/00b90ce6-9408-5edd-8557-fd5b7cc7c421
-- title:
--   Affine Pf: Affine of
-- statement:
--   The Affine Pf construction uses the Affine of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AffinePf.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AffinePf.lean#L30-L43

import Definitions.hex_ec.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_GlobalPf
import Definitions.hex_de.hex_47.Def_Development_EtaleCohomology_EtaleSheaves_AffinePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.GlobalPf
open LateralTheory LateralTheory.E LateralTheory.E.AffinePf

theorem LateralTheory.E.AffinePf.Affine_of : Affine := by sorry
