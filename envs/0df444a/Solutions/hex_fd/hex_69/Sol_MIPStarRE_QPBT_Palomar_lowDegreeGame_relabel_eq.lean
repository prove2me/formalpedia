-- Prove2me | solution 1 for MIPStarRE.QPBT.Palomar.lowDegreeGame_relabel_eq
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-28T00:56:54.332217+00:00
-- url     : https://prove2.me/submissions/88950c2f-68da-43d8-b330-ab7bbbfe2f77

-- Generated proof for MIPStarRE.QPBT.Palomar.lowDegreeGame_relabel_eq.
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
import Definitions.hex_60.hex_a0.Def_QPBT_QPBT_Algebra_FieldBasis
import Definitions.hex_82.hex_a7.Def_QPBT_QPBT_Palomar_Bridge
import Definitions.hex_c7.hex_61.Def_QPBT_QPBT_Palomar_Definitions
import Definitions.hex_f7.hex_7f.Def_QPBT_QPBT_Palomar_LowDegreeGameBridge
import Definitions.hex_59.hex_99.Def_QPBT_QPBT_Palomar_LowDegreeGameStrategyBridge
import Definitions.hex_55.hex_df.Def_QPBT_QPBT_Test_LowDegreeGame
import Mathlib
import Theorems.hex_05.hex_64.Thm_MIPStarRE_QPBT_Palomar_lowDegreeQuestionPMF_map
import Theorems.hex_3f.hex_ca.Thm_MIPStarRE_QPBT_Palomar_lowDegreeWin_equiv

namespace MIPStarRE.QPBT.Palomar
end MIPStarRE.QPBT.Palomar
namespace MIPStarRE.QPBT.Palomar.Game
end MIPStarRE.QPBT.Palomar.Game
namespace MIPStarRE.QPBT.Palomar.POVM
end MIPStarRE.QPBT.Palomar.POVM
namespace MIPStarRE.QPBT.Palomar.Strategy
end MIPStarRE.QPBT.Palomar.Strategy

/-!
# Strategy bridge for the compact low individual degree game

This module transports compact strategies across the exact question and answer
equivalences of `LowDegreeGameBridge`.  The transported game is the existing
low-degree game, and every compact strategy has exactly the same Born value
after conversion through the Palomar foundation bridge.

## References

`references/qpbt-paper/08_classical_and_quantum_low_degree_tests.tex:31-440`.
-/



open scoped BigOperators

open MIPStarRE.QPBT.Palomar



open MIPStarRE.QPBT.Palomar.POVM









open MIPStarRE.QPBT.Palomar.Game







open MIPStarRE.QPBT.Palomar.Strategy

theorem solution (P : _root_.MIPStarRE.QPBT.LdParams) :
    _root_.MIPStarRE.QPBT.Palomar.Game.relabel
        (_root_.MIPStarRE.QPBT.Palomar.lowDegreeGame (_root_.MIPStarRE.QPBT.Palomar.LowDegreeParams.ofLdParams P)
          (_root_.MIPStarRE.QPBT.binaryRepresentation P.model))
        (_root_.MIPStarRE.QPBT.Palomar.lowDegreeQuestionEquiv P) (_root_.MIPStarRE.QPBT.Palomar.lowDegreeQuestionEquiv P)
        (_root_.MIPStarRE.QPBT.Palomar.lowDegreeAnswerEquiv P) (_root_.MIPStarRE.QPBT.Palomar.lowDegreeAnswerEquiv P) =
      _root_.MIPStarRE.QPBT.Palomar.Game.ofGame (_root_.MIPStarRE.QPBT.ldGame P) := by
  apply _root_.MIPStarRE.QPBT.Palomar.Game.ext
  · exact _root_.MIPStarRE.QPBT.Palomar.lowDegreeQuestionPMF_map P
  · funext x y a b
    change _root_.MIPStarRE.QPBT.Palomar.lowDegreeWin (_root_.MIPStarRE.QPBT.Palomar.LowDegreeParams.ofLdParams P)
        (_root_.MIPStarRE.QPBT.binaryRepresentation P.model)
        ((_root_.MIPStarRE.QPBT.Palomar.lowDegreeQuestionEquiv P).symm x) ((_root_.MIPStarRE.QPBT.Palomar.lowDegreeQuestionEquiv P).symm y)
        ((_root_.MIPStarRE.QPBT.Palomar.lowDegreeAnswerEquiv P).symm a) ((_root_.MIPStarRE.QPBT.Palomar.lowDegreeAnswerEquiv P).symm b) =
      _root_.MIPStarRE.QPBT.ldWinPredicate P x y a b
    simpa using _root_.MIPStarRE.QPBT.Palomar.lowDegreeWin_equiv P
      ((_root_.MIPStarRE.QPBT.Palomar.lowDegreeQuestionEquiv P).symm x) ((_root_.MIPStarRE.QPBT.Palomar.lowDegreeQuestionEquiv P).symm y)
      ((_root_.MIPStarRE.QPBT.Palomar.lowDegreeAnswerEquiv P).symm a) ((_root_.MIPStarRE.QPBT.Palomar.lowDegreeAnswerEquiv P).symm b)
