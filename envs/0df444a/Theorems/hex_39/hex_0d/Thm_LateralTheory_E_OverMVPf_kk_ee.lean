-- Prove2me | Theorems.hex_39.hex_0d.Thm_LateralTheory_E_OverMVPf_kk_ee
-- name    : LateralTheory.E.OverMVPf.kk_ee
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T06:32:10.268166+00:00
-- url     : https://prove2.me/theorems/390d8861-cb05-52a0-94a7-2cdd47c8dde9
-- title:
--   Over MVPf: kk ee
-- statement:
--   The Over MVPf construction uses the kk ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/OverMVPf.lean#L91-L94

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

theorem LateralTheory.E.OverMVPf.kk_ee (p : X ⟶ S) (V W : S.Opens) : kk p V W ≫ ee p V W = 𝟙 _ := by sorry
