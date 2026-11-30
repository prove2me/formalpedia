-- Prove2me | Theorems.hex_1f.hex_61.Thm_LateralTheory_E_ZarIndPf_bij_top
-- name    : LateralTheory.E.ZarIndPf.bij_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:35.978183+00:00
-- url     : https://prove2.me/theorems/1f6172c3-c456-51d9-865c-b1e846f27513
-- title:
--   Zar Ind Pf: bij top
-- statement:
--   The Zar Ind Pf construction uses the bij top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZarIndPf.lean#L40-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZarIndPf.lean#L40-L57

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

theorem LateralTheory.E.ZarIndPf.bij_top {q : ℕ} {i n : ℤ} {Y X S : Scheme.{0}} (f : Y ⟶ X) (p : X ⟶ S) [IsIso (⊤ : S.Opens).ι] (h : Bij q i n f p ⊤) :
    Function.Bijective (pull _ (sch.map f) (tw q i) n) := by sorry
