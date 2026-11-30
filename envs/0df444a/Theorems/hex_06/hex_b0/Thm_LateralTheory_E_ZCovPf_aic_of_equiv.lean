-- Prove2me | Theorems.hex_06.hex_b0.Thm_LateralTheory_E_ZCovPf_aic_of_equiv
-- name    : LateralTheory.E.ZCovPf.aic_of_equiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:52:57.995498+00:00
-- url     : https://prove2.me/theorems/06b07a48-65e5-5306-abb6-5f9b1d384559
-- title:
--   ZCov Pf: aic of equiv
-- statement:
--   The ZCov Pf construction uses the aic of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZCovPf.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZCovPf.lean#L9-L17

import Definitions.hex_b1.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_LineHighPf
import Definitions.hex_4d.hex_4e.Def_Development_EtaleCohomology_EtaleSheaves_ZCovPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.LineHighPf
open LateralTheory LateralTheory.E LateralTheory.E.ZCovPf
set_option linter.style.haveILetI false

theorem LateralTheory.E.ZCovPf.aic_of_equiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (h : AIC R) : AIC S := by sorry
