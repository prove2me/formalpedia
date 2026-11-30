-- Prove2me | solution 1 for MIPStarRE.QPBT.WinImplications.lowDegreeConsistency_eq_mismatch
-- status  : ACCEPTED   (prove)
-- author  : @Dengnifer
-- created : 2026-10-28T02:37:31.73009+00:00
-- url     : https://prove2.me/submissions/6e86f807-76ca-43e7-8015-864cf5ccae62

-- Generated proof for MIPStarRE.QPBT.WinImplications.lowDegreeConsistency_eq_mismatch.
import Definitions.hex_34.hex_ec.Def_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_2e.hex_d7.Def_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_b8.hex_85.Def_LIDT_MIPStarRE_LDT_Basic_Distribution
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
import Definitions.hex_60.hex_a0.Def_QPBT_QPBT_Algebra_FieldBasis
import Definitions.hex_90.hex_d1.Def_QPBT_QPBT_Algebra_Pauli
import Definitions.hex_13.hex_79.Def_QPBT_QPBT_Games_Consistency
import Definitions.hex_7c.hex_cf.Def_QPBT_QPBT_Games_Defs
import Definitions.hex_f4.hex_84.Def_QPBT_QPBT_Observables_Defs
import Definitions.hex_30.hex_0b.Def_QPBT_QPBT_Observables_LineDefs
import Definitions.hex_8e.hex_e3.Def_QPBT_QPBT_Observables_WinImplications_LowDegree
import Definitions.hex_ad.hex_af.Def_QPBT_QPBT_Observables_WinImplications_Setup
import Definitions.hex_55.hex_df.Def_QPBT_QPBT_Test_LowDegreeGame
import Definitions.hex_16.hex_4a.Def_QPBT_QPBT_Test_PauliBasisTest
import Mathlib
import Theorems.hex_e7.hex_8e.Thm_LIDT_MIPStarRE_Quantum_Measurement_postprocess_comp
import Theorems.hex_96.hex_41.Thm_MIPStarRE_QPBT_WinImplications_consistencyDefect_postprocess_eq_mismatch
import Theorems.hex_c4.hex_25.Thm_MIPStarRE_QPBT_consistencyDefect_congr

namespace LIDT.MIPStarRE.LDT
end LIDT.MIPStarRE.LDT
namespace LIDT.MIPStarRE.Quantum
end LIDT.MIPStarRE.Quantum
namespace MIPStarRE.QPBT
end MIPStarRE.QPBT
namespace MIPStarRE.QPBT.WinImplications
end MIPStarRE.QPBT.WinImplications

/-!
# Low-degree winning implications

This module proves the exact line-point and Pauli-basis consistency bounds.

## References

The line-point and Pauli-basis consistency theorems prove items 2 and 3
of `lem:qld-win-implications`
from `references/qpbt-paper/14_analysis_of_the_pauli_basis_test.tex:192-267`
and blueprint `lem:qld-win-implications` and `lem:qld-win-implications-obs`.
-/



open scoped BigOperators Matrix ComplexOrder

open MIPStarRE.QPBT

open LIDT.MIPStarRE.LDT hiding Measurement
open LIDT.MIPStarRE.Quantum



open MIPStarRE.QPBT.WinImplications
attribute [local instance] _root_.MIPStarRE.QPBT.WinImplications.instDecidableRel_qPBT
attribute [local instance] _root_.MIPStarRE.QPBT.WinImplications.linePointFintypeCanonical

theorem solution {P : _root_.MIPStarRE.QPBT.AdmissibleParams} {ε : ℝ}
    (S : _root_.MIPStarRE.QPBT.ProjectiveSetting P ε) (W : _root_.MIPStarRE.QPBT.PauliKind) :
    _root_.MIPStarRE.QPBT.consistencyDefect (_root_.MIPStarRE.QPBT.linePointDist P.toLdParams)
        (fun sample a => _root_.MIPStarRE.QPBT.heteroKron
          ((S.lineEvalMeas .alice W sample.1 sample.2).effect a) 1)
        (fun sample a => _root_.MIPStarRE.QPBT.heteroKron 1
          ((S.pointMeasOption .bob W sample.2).effect a))
        S.toStrategy.ψ =
      _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.MIPStarRE.QPBT.linePointDist P.toLdParams) (fun sample =>
        _root_.MIPStarRE.QPBT.outcomeEventWeight S.toStrategy
          (_root_.MIPStarRE.QPBT.ProjectiveSetting.lineQuestion P W sample.1)
          (_root_.MIPStarRE.QPBT.ProjectiveSetting.pointQuestion P W sample.2)
          (fun A B =>
            _root_.MIPStarRE.QPBT.evalOpt sample.1 sample.2
                (_root_.MIPStarRE.QPBT.ProjectiveSetting.lineAnswerOrZero P sample.1 A) ≠
              some (_root_.MIPStarRE.QPBT.ProjectiveSetting.pointAnswerOrZero B))) := by
  let X := _root_.MIPStarRE.QPBT.LineDesc P.toLdParams × (Fin P.m → _root_.MIPStarRE.QPBT.PauliScalar P)
  let qA : X → _root_.MIPStarRE.QPBT.PauliQuestion P := fun sample =>
    _root_.MIPStarRE.QPBT.ProjectiveSetting.lineQuestion P W sample.1
  let qB : X → _root_.MIPStarRE.QPBT.PauliQuestion P := fun sample =>
    _root_.MIPStarRE.QPBT.ProjectiveSetting.pointQuestion P W sample.2
  let fA : X → _root_.MIPStarRE.QPBT.PauliAnswer P → Option (_root_.MIPStarRE.QPBT.PauliScalar P) := fun sample A =>
    _root_.MIPStarRE.QPBT.evalOpt sample.1 sample.2 (_root_.MIPStarRE.QPBT.ProjectiveSetting.lineAnswerOrZero P sample.1 A)
  let fB : X → _root_.MIPStarRE.QPBT.PauliAnswer P → Option (_root_.MIPStarRE.QPBT.PauliScalar P) := fun _ B =>
    some (_root_.MIPStarRE.QPBT.ProjectiveSetting.pointAnswerOrZero B)
  have h := _root_.MIPStarRE.QPBT.WinImplications.consistencyDefect_postprocess_eq_mismatch
    (X := X) (_root_.MIPStarRE.QPBT.linePointDist P.toLdParams) S.toStrategy qA qB fA fB
  have hA : ∀ (sample : X) c,
      _root_.MIPStarRE.QPBT.heteroKron ((S.lineEvalMeas .alice W sample.1 sample.2).effect c)
          (1 : _root_.LIDT.MIPStarRE.Quantum.Op S.toStrategy.ιB) =
        _root_.MIPStarRE.QPBT.heteroKron
          (((S.toStrategy.A (qA sample)).postprocess (fA sample)).effect c)
          (1 : _root_.LIDT.MIPStarRE.Quantum.Op S.toStrategy.ιB) := by
    intro sample c
    congr 1
    unfold _root_.MIPStarRE.QPBT.ProjectiveSetting.lineEvalMeas _root_.MIPStarRE.QPBT.ProjectiveSetting.lineMeas qA fA
    rw [_root_.LIDT.MIPStarRE.Quantum.Measurement.postprocess_comp]
    rfl
  have hB : ∀ (sample : X) c,
      _root_.MIPStarRE.QPBT.heteroKron (1 : _root_.LIDT.MIPStarRE.Quantum.Op S.toStrategy.ιA)
          ((S.pointMeasOption .bob W sample.2).effect c) =
        _root_.MIPStarRE.QPBT.heteroKron (1 : _root_.LIDT.MIPStarRE.Quantum.Op S.toStrategy.ιA)
          (((S.toStrategy.B (qB sample)).postprocess (fB sample)).effect c) := by
    intro sample c
    congr 1
    unfold _root_.MIPStarRE.QPBT.ProjectiveSetting.pointMeasOption _root_.MIPStarRE.QPBT.ProjectiveSetting.pointMeas qB fB
    rw [_root_.LIDT.MIPStarRE.Quantum.Measurement.postprocess_comp]
    rfl
  calc
    _root_.MIPStarRE.QPBT.consistencyDefect (_root_.MIPStarRE.QPBT.linePointDist P.toLdParams)
        (fun sample a => _root_.MIPStarRE.QPBT.heteroKron
          ((S.lineEvalMeas .alice W sample.1 sample.2).effect a) 1)
        (fun sample a => _root_.MIPStarRE.QPBT.heteroKron 1
          ((S.pointMeasOption .bob W sample.2).effect a))
        S.toStrategy.ψ =
        _root_.MIPStarRE.QPBT.consistencyDefect (_root_.MIPStarRE.QPBT.linePointDist P.toLdParams)
          (fun sample c => _root_.MIPStarRE.QPBT.heteroKron
            (((S.toStrategy.A (qA sample)).postprocess (fA sample)).effect c) 1)
          (fun sample c => _root_.MIPStarRE.QPBT.heteroKron 1
            (((S.toStrategy.B (qB sample)).postprocess (fB sample)).effect c))
          S.toStrategy.ψ := _root_.MIPStarRE.QPBT.consistencyDefect_congr _ _ _ _ _ _ hA hB
    _ = _root_.LIDT.MIPStarRE.LDT.avgOver (_root_.MIPStarRE.QPBT.linePointDist P.toLdParams) (fun sample =>
        _root_.MIPStarRE.QPBT.outcomeEventWeight S.toStrategy (qA sample) (qB sample)
          (fun A B => fA sample A ≠ fB sample B)) := h
    _ = _ := by rfl
