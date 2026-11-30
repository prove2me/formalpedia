-- Prove2me | Theorems.hex_34.hex_30.Thm_LateralTheory_E_AcycQAPf_AcycQA_of
-- name    : LateralTheory.E.AcycQAPf.AcycQA_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:31.586373+00:00
-- url     : https://prove2.me/theorems/3430b1f6-df18-4a82-acb3-0126052876cc
-- title:
--   Acyc QAPf: Acyc QA of
-- statement:
--   The Acyc QAPf construction uses the Acyc QA of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AcycQAPf.lean#L26-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AcycQAPf.lean#L26-L48

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_00.hex_ec.Def_Development_EtaleCohomology_EtaleSheaves_AcycQAPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut
open LateralTheory LateralTheory.E LateralTheory.E.AcycQAPf

theorem LateralTheory.E.AcycQAPf.AcycQA_of (hQ : QAClosed) (hZ : ZarLocal) (hM : MV) (hH : EtaleDegreeZeroCohomologyEquivLocallyConstantFunctions) (hL : LCSplit) (hD : Deg0) (hC : Cover) :
    AcycQA := by sorry
