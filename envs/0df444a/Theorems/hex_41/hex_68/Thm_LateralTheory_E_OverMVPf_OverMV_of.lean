-- Prove2me | Theorems.hex_41.hex_68.Thm_LateralTheory_E_OverMVPf_OverMV_of
-- name    : LateralTheory.E.OverMVPf.OverMV_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:32:04.481152+00:00
-- url     : https://prove2.me/theorems/41687ad7-7a7e-5a9a-b56e-7f52fca2b9b1
-- title:
--   Over MVPf: Over MV of
-- statement:
--   The Over MVPf construction uses the Over MV of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L126-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L126-L149

import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
import Definitions.hex_fc.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_OverMVPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf LateralTheory.E.InjStepPf
open LateralTheory LateralTheory.E LateralTheory.E.OverMVPf
variable {X S : Scheme.{0}}

theorem LateralTheory.E.OverMVPf.OverMV_of : OverMV := by sorry
