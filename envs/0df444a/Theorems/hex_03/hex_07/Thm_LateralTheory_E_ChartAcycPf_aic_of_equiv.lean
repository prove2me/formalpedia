-- Prove2me | Theorems.hex_03.hex_07.Thm_LateralTheory_E_ChartAcycPf_aic_of_equiv
-- name    : LateralTheory.E.ChartAcycPf.aic_of_equiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:53:51.748707+00:00
-- url     : https://prove2.me/theorems/03075662-0606-593e-8543-08b48ed44816
-- title:
--   Chart Acyc Pf: aic of equiv
-- statement:
--   The Chart Acyc Pf construction uses the aic of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartAcycPf.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartAcycPf.lean#L17-L26

import Definitions.hex_49.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LineOneCut
import Definitions.hex_dd.hex_85.Def_Development_EtaleCohomology_EtaleSheaves_ChartAcycPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.LineOneCut
open LateralTheory LateralTheory.E LateralTheory.E.ChartAcycPf

theorem LateralTheory.E.ChartAcycPf.aic_of_equiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (h : AIC R) : AIC S := by sorry
