-- Prove2me | Theorems.hex_48.hex_82.Thm_LateralTheory_E_ZarIndPf_Step_of
-- name    : LateralTheory.E.ZarIndPf.Step_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:33.485905+00:00
-- url     : https://prove2.me/theorems/4882ba3c-2ec4-587f-961e-c7b8ef252988
-- title:
--   Zar Ind Pf: Step of
-- statement:
--   The Zar Ind Pf construction uses the Step of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZarIndPf.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZarIndPf.lean#L30-L32

import Definitions.hex_20.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_StalkGerm
import Definitions.hex_9a.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_ZarIndPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf
open LateralTheory LateralTheory.E LateralTheory.E.ZarIndPf

theorem LateralTheory.E.ZarIndPf.Step_of (h1 : InjStep) (h2 : SurjStep) : Step := by sorry
