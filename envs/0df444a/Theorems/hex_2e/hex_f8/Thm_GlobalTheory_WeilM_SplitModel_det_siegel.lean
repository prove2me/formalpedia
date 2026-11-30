-- Prove2me | Theorems.hex_2e.hex_f8.Thm_GlobalTheory_WeilM_SplitModel_det_siegel
-- name    : GlobalTheory.WeilM.SplitModel.det_siegel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:47:03.674164+00:00
-- url     : https://prove2.me/theorems/2ef80aa8-dd00-508c-a232-62a7c8f6e7c5
-- title:
--   Split Model: det siegel
-- statement:
--   The Split Model construction uses the det siegel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L156-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L156-L191

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Theorems.hex_ec.hex_35.Thm_GlobalTheory_WeilM_det_siegel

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
variable [Invertible (2 : K)]
omit [Invertible (2 : K)]

theorem GlobalTheory.WeilM.SplitModel.det_siegel (p : UG (sw K) (dbl (J₁ K))) (t : GL Unit (K × K))
    (h : ((p : GL (Unit ⊕ Unit) (K × K)) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) (K × K)) * (diagCols Unit : Matrix (Unit ⊕ Unit) Unit (K × K)) =
      (diagCols Unit : Matrix (Unit ⊕ Unit) Unit (K × K)) * (t : Matrix Unit Unit (K × K))) :
    (((g₁ _ p : GL (Unit ⊕ Unit) K) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K) *ᵥ fun _ => (1 : K)) = (fun _ => ((t : Matrix Unit Unit (K × K)) () ()).1) ∧
    ((g₁ _ p : GL (Unit ⊕ Unit) K) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K).det * ((t : Matrix Unit Unit (K × K)) () ()).2 =
      ((t : Matrix Unit Unit (K × K)) () ()).1 := by sorry
