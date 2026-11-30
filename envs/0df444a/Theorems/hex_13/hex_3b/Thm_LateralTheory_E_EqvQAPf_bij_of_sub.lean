-- Prove2me | Theorems.hex_13.hex_3b.Thm_LateralTheory_E_EqvQAPf_bij_of_sub
-- name    : LateralTheory.E.EqvQAPf.bij_of_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:10.201846+00:00
-- url     : https://prove2.me/theorems/133bb9ba-f8b6-555d-8eb2-a7588e3c441e
-- title:
--   Eqv QAPf: bij of sub
-- statement:
--   The Eqv QAPf construction uses the bij of sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EqvQAPf.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EqvQAPf.lean#L20-L22

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_1c.hex_ac.Def_Development_EtaleCohomology_EtaleSheaves_EqvQAPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.EqvQAPf

theorem LateralTheory.E.EqvQAPf.bij_of_sub {A B : Type*} [AddZeroClass A] [AddZeroClass B] [Subsingleton A] [Subsingleton B] (f : A →+ B) :
    Function.Bijective f := by sorry
