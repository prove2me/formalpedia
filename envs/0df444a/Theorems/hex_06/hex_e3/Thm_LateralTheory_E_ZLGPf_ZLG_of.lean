-- Prove2me | Theorems.hex_06.hex_e3.Thm_LateralTheory_E_ZLGPf_ZLG_of
-- name    : LateralTheory.E.ZLGPf.ZLG_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:48:23.914078+00:00
-- url     : https://prove2.me/theorems/06e30572-1aa2-5ce2-bd49-525b2e00c2b5
-- title:
--   ZLGPf: ZLG of
-- statement:
--   The ZLGPf construction uses the ZLG of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkGerm.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkGerm.lean#L35-L37

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_20.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_StalkGerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.ZLGPf
variable {Y X S : Scheme.{0}}

theorem LateralTheory.E.ZLGPf.ZLG_of (hC : Cont) (hM : MV) (h1 : StalkGerm) (h2 : ZarInd) : ZLG := by sorry
