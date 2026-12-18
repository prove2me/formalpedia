-- Prove2me | Theorems.hex_03.hex_05.Thm_GlobalTheory_T_counit_cotangentClass_powerSeriesEvalAtNilpotent
-- name    : GlobalTheory.T.counit_cotangentClass_powerSeriesEvalAtNilpotent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:33:09.930507+00:00
-- url     : https://prove2.me/theorems/0305e62e-a30a-5fb5-bcff-d7b6a003f85e
-- title:
--   T: counit cotangent Class power Series Eval At Nilpotent
-- statement:
--   The T construction uses the counit cotangent Class power Series Eval At Nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CounitCotangentClassPowerSeriesEvalAtNilpotentStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CounitCotangentClassPowerSeriesEvalAtNilpotentStatement.lean#L9-L10

import Mathlib
import Definitions.hex_dd.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CounitCotangentClassPowerSeriesEvalAtNilpotent
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_00.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CounitCotangentClassPowerSeriesEvalAtNilpotentStatement
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.counit_cotangentClass_powerSeriesEvalAtNilpotent : ∀ (k : Type) [CommRing k] (d : ℕ) (A : Type) [CommRing A] [Bialgebra k A] (x : Fin d → A) (hx : ∀ i, IsNilpotent (x i)), (∀ i, Coalgebra.counit (R := k) (x i) = 0) → ∀ f : MvPowerSeries (Fin d) k, Coalgebra.counit (R := k) (evA k x hx f) = constantCoeff f ∧ dUnit k (evA k x hx f) = ∑ i, lin f i • dUnit k (x i) := by sorry
