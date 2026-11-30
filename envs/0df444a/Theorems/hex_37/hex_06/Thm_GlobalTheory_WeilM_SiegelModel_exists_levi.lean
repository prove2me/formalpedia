-- Prove2me | Theorems.hex_37.hex_06.Thm_GlobalTheory_WeilM_SiegelModel_exists_levi
-- name    : GlobalTheory.WeilM.SiegelModel.exists_levi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:21:34.860512+00:00
-- url     : https://prove2.me/theorems/37068c8a-2ee0-5abd-9d23-b69ab0ba0952
-- title:
--   Siegel Model: exists levi
-- statement:
--   The Siegel Model construction uses the exists levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L479-L509
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L479-L509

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
open MeasureTheory Matrix ValuativeRel NumberField
open scoped NNReal Topology
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SiegelModel
variable {R : Type} [CommRing R] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]
variable [Invertible (2 : R)]

theorem GlobalTheory.WeilM.SiegelModel.exists_levi {ξ : E} (hq : IsQuad c ξ) (JB : Matrix Unit Unit E) (t : Eˣ) :
    ∃ (p : UG c (dbl JB)) (T : GL Unit E), GeneralLinearGroup.det T = t ∧
      ((p : GL (Unit ⊕ Unit) E) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) E) * (diagCols Unit : Matrix (Unit ⊕ Unit) Unit E) =
      (diagCols Unit : Matrix (Unit ⊕ Unit) Unit E) * (T : Matrix Unit Unit E) := by sorry
