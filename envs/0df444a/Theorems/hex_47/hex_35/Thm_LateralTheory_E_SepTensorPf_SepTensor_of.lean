-- Prove2me | Theorems.hex_47.hex_35.Thm_LateralTheory_E_SepTensorPf_SepTensor_of
-- name    : LateralTheory.E.SepTensorPf.SepTensor_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:42:22.068583+00:00
-- url     : https://prove2.me/theorems/47358a19-e2e4-5533-8115-1cff814bd07e
-- title:
--   Sep Tensor Pf: Sep Tensor of
-- statement:
--   The Sep Tensor Pf construction uses the Sep Tensor of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SepTensorPf.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SepTensorPf.lean#L8-L19

import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
import Definitions.hex_d8.hex_aa.Def_Development_EtaleCohomology_EtaleSheaves_SepTensorPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.SepTensorPf

theorem LateralTheory.E.SepTensorPf.SepTensor_of : LateralTheory.E.SHTensorPf.SepTensor := by sorry
