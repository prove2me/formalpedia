-- Prove2me | Theorems.hex_33.hex_2c.Thm_LateralTheory_E_SurjStepPf_resO_refl
-- name    : LateralTheory.E.SurjStepPf.resO_refl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:57:53.439129+00:00
-- url     : https://prove2.me/theorems/332cd2f3-3b44-50b3-baed-0817d1f2c259
-- title:
--   Surj Step Pf: res O refl
-- statement:
--   The Surj Step Pf construction uses the res O refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjStepPf.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SurjStepPf.lean#L37-L38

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

theorem LateralTheory.E.SurjStepPf.resO_refl (p : X ⟶ S) (U : S.Opens) : resO p (le_refl U) = 𝟙 _ := by sorry
