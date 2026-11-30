-- Prove2me | Theorems.hex_1b.hex_4a.Thm_LateralTheory_E_SurjStepPf_SurjStep_of
-- name    : LateralTheory.E.SurjStepPf.SurjStep_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:54.322525+00:00
-- url     : https://prove2.me/theorems/1b4a1c79-42e2-5f8b-b4d8-69522e91deba
-- title:
--   Surj Step Pf: Surj Step of
-- statement:
--   The Surj Step Pf construction uses the Surj Step of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjStepPf.lean#L154-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjStepPf.lean#L154-L194

import Definitions.hex_9a.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_ZarIndPf
import Definitions.hex_cc.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_SurjStepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf
open LateralTheory LateralTheory.E LateralTheory.E.SurjStepPf
set_option linter.unusedSimpArgs false
variable {X S : Scheme.{0}}

theorem LateralTheory.E.SurjStepPf.SurjStep_of : SurjStep := by sorry
