-- Prove2me | Theorems.hex_0c.hex_0c.Thm_GlobalTheory_WeilM_SplitModel_om_split_real
-- name    : GlobalTheory.WeilM.SplitModel.om_split_real
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:10:57.739123+00:00
-- url     : https://prove2.me/theorems/0c0cc53f-e8a8-51a9-a3ee-8c48371ef35c
-- title:
--   Split Model: om split real
-- statement:
--   The Split Model construction uses the om split real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L396-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L396-L416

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

theorem GlobalTheory.WeilM.SplitModel.om_split_real {ι : Type} [Fintype ι] [DecidableEq ι] [Invertible (2 : ℝ)] (ψ : AddChar ℝ ℂ) (lam : ℝˣ →* ℂ)
    (J : Matrix ι ι (ℝ × ℝ)) (hJ : IsHerm (sw ℝ) J) :
    IsSplitting realClass ψ (darb J hJ) (actB (sw ℝ)) (om lam J) := by sorry
