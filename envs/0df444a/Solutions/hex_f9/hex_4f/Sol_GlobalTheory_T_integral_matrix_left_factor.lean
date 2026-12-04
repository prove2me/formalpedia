-- Prove2me | solution 1 for GlobalTheory.T.integral_matrix_left_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:02:41.729665+00:00
-- url     : https://prove2.me/submissions/91252079-66bf-48c4-8227-2972e24359db

import Mathlib
import Definitions.hex_fd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMatrixLeftFactor
import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMatrixLeftFactorStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_61.hex_ae.Thm_GlobalTheory_GJReg_exists_gl_rowSpan_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (s : k),
    s ≠ 0 → ∀ X : Matrix (Fin n) (Fin n) k, ∃ (h : GL (Fin n) k) (A B C D : Matrix (Fin n) (Fin n) k),
      A ∈ intM k (Fin n) (Fin n) ∧ B ∈ intM k (Fin n) (Fin n) ∧ C ∈ intM k (Fin n) (Fin n) ∧ D ∈ intM k (Fin n) (Fin n) ∧
      h.val = A * X + s • B ∧ X = C * h.val ∧ s • (1 : Matrix (Fin n) (Fin n) k) = D * h.val := by
  first | exact @GlobalTheory.GJReg.exists_gl_rowSpan_int | exact GlobalTheory.GJReg.exists_gl_rowSpan_int | (intros; apply GlobalTheory.GJReg.exists_gl_rowSpan_int <;> assumption)
end _root_.GlobalTheory.T
