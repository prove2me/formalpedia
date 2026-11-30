-- Prove2me | Theorems.hex_20.hex_ec.Thm_GlobalTheory_AlmostEt_Inhab_isTrData_prod
-- name    : GlobalTheory.AlmostEt.Inhab.isTrData_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:38:06.11573+00:00
-- url     : https://prove2.me/theorems/20ec38c9-5a05-44a8-833c-244df79aaa08
-- title:
--   Inhab: is Tr Data prod
-- statement:
--   The Inhab construction uses the is Tr Data prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L122-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L122-L137

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.Inhab

theorem GlobalTheory.AlmostEt.Inhab.isTrData_prod :
    IsTrData (⊥ : Subalgebra ℤ (ℤ × ℤ)) ⊤ (fun x => (x.1 + x.2, x.1 + x.2))
      ![((1 : ℤ), (0 : ℤ)), (0, 1)] ![((1 : ℤ), (0 : ℤ)), (0, 1)] 1 := by sorry
