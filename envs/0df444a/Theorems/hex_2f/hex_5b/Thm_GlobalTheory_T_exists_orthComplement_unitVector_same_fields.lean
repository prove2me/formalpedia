-- Prove2me | Theorems.hex_2f.hex_5b.Thm_GlobalTheory_T_exists_orthComplement_unitVector_same_fields
-- name    : GlobalTheory.T.exists_orthComplement_unitVector_same_fields
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:31:04.430467+00:00
-- url     : https://prove2.me/theorems/2f5ba204-0ab0-5651-bb8e-a869cd0a0b35
-- title:
--   T: exists orth Complement unit Vector same fields
-- statement:
--   The T construction uses the exists orth Complement unit Vector same fields property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthComplementUnitVectorSameFieldsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthComplementUnitVectorSameFieldsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthComplementUnitVectorSameFields
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_3d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthComplementUnitVectorSameFieldsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_orthComplement_unitVector_same_fields : ∀ (I I' : AutInst) (e : I'.E ≃+* I.E) (s : Bool) (x : Fin I.n → I.E) (A : Matrix (Fin I.n) (Fin I'.n) I.E) (xf : I.Gf), IsPerpInst I I' e s x A xf → ∃ (D : Sib I) (B : Matrix (Fin I.n) (Fin D.n) I.E), IsPerp D s x B xf ∧ ∀ (c : InfinitePlace I.F → ℝ) (μ : Measure D.inst.Gf) [SigmaFinite μ] [μ.IsHaarMeasure] (c' : InfinitePlace I'.F → ℝ) (μ' : Measure I'.Gf) [SigmaFinite μ'] [μ'.IsHaarMeasure], IsGaugeAll D.inst c → IsGaugeAll I' c' → gaugeVol D.inst c μ = gaugeVol I' c' μ' := by sorry
