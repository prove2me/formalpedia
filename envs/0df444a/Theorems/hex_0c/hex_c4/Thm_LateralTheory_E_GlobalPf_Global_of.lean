-- Prove2me | Theorems.hex_0c.hex_c4.Thm_LateralTheory_E_GlobalPf_Global_of
-- name    : LateralTheory.E.GlobalPf.Global_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:39:24.639352+00:00
-- url     : https://prove2.me/theorems/0cc4ea6c-65f4-5820-af01-4999a5141f0d
-- title:
--   Global Pf: Global of
-- statement:
--   The Global Pf construction uses the Global of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GlobalPf.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GlobalPf.lean#L19-L27

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_ec.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_GlobalPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.GlobalPf

theorem LateralTheory.E.GlobalPf.Global_of (hZ : ZarLocal) (hA : Affine) (hL : LocEt) : Global := by sorry
