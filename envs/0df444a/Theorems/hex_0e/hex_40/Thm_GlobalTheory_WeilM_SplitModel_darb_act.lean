-- Prove2me | Theorems.hex_0e.hex_40.Thm_GlobalTheory_WeilM_SplitModel_darb_act
-- name    : GlobalTheory.WeilM.SplitModel.darb_act
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:21:43.233511+00:00
-- url     : https://prove2.me/theorems/0e40c48e-74b1-5942-b85e-e3e344e4dccd
-- title:
--   Split Model: darb act
-- statement:
--   The Split Model construction uses the darb act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L92-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L92-L106

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal Classical
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SplitModel
variable {K : Type} [Field K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.WeilM.SplitModel.darb_act (J : Matrix ι ι (K × K)) (hJ : IsHerm (sw K) J) (g : UG (sw K) J) (w : Matrix Unit ι (K × K)) :
    (darb J hJ).e (actB (sw K) g w) = (((g₁ J g : GL ι K) : Matrix ι ι K) *ᵥ ((darb J hJ).e w).1,
      (((g₁ J g)⁻¹ : GL ι K) : Matrix ι ι K)ᵀ *ᵥ ((darb J hJ).e w).2) := by sorry
