-- Prove2me | solution 1 for MIPStarRE.QPBT.outcomeWeight_sum_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-27T22:28:35.414354+00:00
-- url     : https://prove2.me/submissions/2e43dfbf-a612-41fa-91d1-c25bd5261d82

-- Generated proof for MIPStarRE.QPBT.outcomeWeight_sum_eq_one.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b0.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_3e.hex_8c.Def_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_17.hex_1a.Def_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_a3.hex_4d.Def_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_15.hex_b4.Def_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_54.hex_25.Def_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_b4.hex_4e.Def_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_73.hex_c7.Def_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_a4.hex_6f.Def_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_ff.hex_c2.Def_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_d2.hex_59.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Families
import Definitions.hex_15.hex_1b.Def_LIDT_MIPStarRE_LDT_Pasting_Defs_Interpolation
import Definitions.hex_42.hex_fd.Def_LIDT_MIPStarRE_LDT_Tactic_AvgCongr
import Definitions.hex_8a.hex_1f.Def_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_f9.hex_2d.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_c1.hex_e3.Def_LIDT_MIPStarRE_Quantum_Measurement
import Definitions.hex_7c.hex_cf.Def_QPBT_QPBT_Games_Defs

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace LIDT.MIPStarRE.Quantum
end LIDT.MIPStarRE.Quantum
namespace MIPStarRE.QPBT
end MIPStarRE.QPBT

/-!
# Games, tensor-product strategies, and value

This file provides the finite game carrier used by the Pauli basis test.  Pure
states are vectors in `EuclideanSpace`, and POVMs use the project's matrix
`Measurement` structure.

## References

The source-facing nodes are blueprint `def:game`, `def:povm-conventions`,
`def:tensor-product-strategy`, and `def:tensor-product-value`.
The paper origin is `references/qpbt-paper/06_nonlocal_games_and_mipstar.tex:10-57`.
-/



open scoped BigOperators Matrix ComplexOrder

open MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT
open LIDT.MIPStarRE.Quantum



attribute [instance] _root_.MIPStarRE.QPBT.Game.questionAFintype _root_.MIPStarRE.QPBT.Game.questionBFintype
  _root_.MIPStarRE.QPBT.Game.answerAFintype _root_.MIPStarRE.QPBT.Game.answerBFintype _root_.MIPStarRE.QPBT.Game.questionADecidableEq
  _root_.MIPStarRE.QPBT.Game.questionBDecidableEq _root_.MIPStarRE.QPBT.Game.answerADecidableEq _root_.MIPStarRE.QPBT.Game.answerBDecidableEq









attribute [instance] _root_.MIPStarRE.QPBT.Strategy.ιAFintype _root_.MIPStarRE.QPBT.Strategy.ιBFintype
  _root_.MIPStarRE.QPBT.Strategy.ιADecidableEq _root_.MIPStarRE.QPBT.Strategy.ιBDecidableEq



/-! ### Algebra of the tensor placement

The shared tensor-placement API.  These identities are used both by the perfect
Magic Square strategy (blueprint `thm:ms-from-ac`) and by the rigidity transfer
step (blueprint `thm:ms-rigidity`), so they live
with the definition rather than in either development. -/





















/- The Euclidean linear map is the shared action used by the value and distance
functionals.  Keeping it at the Euclidean-space level avoids accidentally
using the function-space supremum norm of `Matrix.mulVec`. -/

theorem solution {G : _root_.MIPStarRE.QPBT.Game} (S : _root_.MIPStarRE.QPBT.Strategy G)
    (x : G.QuestionA) (y : G.QuestionB) :
    ∑ a : G.AnswerA, ∑ b : G.AnswerB, _root_.MIPStarRE.QPBT.outcomeWeight S x y a b = 1 := by
  have hsum :
      (∑ a : G.AnswerA, ∑ b : G.AnswerB,
        _root_.MIPStarRE.QPBT.heteroKron ((S.A x).effect a) ((S.B y).effect b)) =
          (1 : _root_.LIDT.MIPStarRE.Quantum.Op (S.ιA × S.ιB)) := by
    ext i j
    simp only [Matrix.sum_apply, _root_.MIPStarRE.QPBT.heteroKron, Matrix.kronecker,
      Matrix.kroneckerMap_apply]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [show (∑ a : G.AnswerA, (S.A x).effect a i.1 j.1) =
        (1 : _root_.LIDT.MIPStarRE.Quantum.Op S.ιA) i.1 j.1 by
      simpa only [Matrix.sum_apply] using congrFun (congrFun (S.A x).sum_eq_one i.1) j.1]
    rw [show (∑ b : G.AnswerB, (S.B y).effect b i.2 j.2) =
        (1 : _root_.LIDT.MIPStarRE.Quantum.Op S.ιB) i.2 j.2 by
      simpa only [Matrix.sum_apply] using congrFun (congrFun (S.B y).sum_eq_one i.2) j.2]
    exact congrFun (congrFun
      (Matrix.one_kronecker_one (m := S.ιA) (n := S.ιB) (α := ℂ)) i) j
  calc
    ∑ a : G.AnswerA, ∑ b : G.AnswerB, _root_.MIPStarRE.QPBT.outcomeWeight S x y a b =
        (inner ℂ S.ψ
          (_root_.MIPStarRE.QPBT.applyOperatorToState
            (∑ a : G.AnswerA, ∑ b : G.AnswerB,
              _root_.MIPStarRE.QPBT.heteroKron ((S.A x).effect a) ((S.B y).effect b)) S.ψ)).re := by
          simp [_root_.MIPStarRE.QPBT.outcomeWeight, _root_.MIPStarRE.QPBT.applyOperatorToState]
    _ = (inner ℂ S.ψ (_root_.MIPStarRE.QPBT.applyOperatorToState 1 S.ψ)).re := by rw [hsum]
    _ = 1 := by
      simp [_root_.MIPStarRE.QPBT.applyOperatorToState, S.ψ_norm]
