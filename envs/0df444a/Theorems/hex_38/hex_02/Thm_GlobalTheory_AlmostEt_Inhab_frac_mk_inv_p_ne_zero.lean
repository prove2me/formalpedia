-- Prove2me | Theorems.hex_38.hex_02.Thm_GlobalTheory_AlmostEt_Inhab_frac_mk_inv_p_ne_zero
-- name    : GlobalTheory.AlmostEt.Inhab.frac_mk_inv_p_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:38:35.936916+00:00
-- url     : https://prove2.me/theorems/3802923a-1dad-5097-9961-9a16dd7fcfe2
-- title:
--   Inhab: frac mk inv p ne zero
-- statement:
--   The Inhab construction uses the frac mk inv p ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L220-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L220-L226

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
open GlobalTheory.K5
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.AlmostEt.Inhab.frac_mk_inv_p_ne_zero (h : IsClo p Ω) :
    (Submodule.Quotient.mk ((p : Ω)⁻¹) : Frac p Ω) ≠ 0 := by sorry
