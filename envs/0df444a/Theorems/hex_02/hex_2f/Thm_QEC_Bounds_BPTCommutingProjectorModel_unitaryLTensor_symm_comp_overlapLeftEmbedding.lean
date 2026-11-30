-- Prove2me | Theorems.hex_02.hex_2f.Thm_QEC_Bounds_BPTCommutingProjectorModel_unitaryLTensor_symm_comp_overlapLeftEmbedding
-- name    : QEC.Bounds.BPTCommutingProjectorModel.unitaryLTensor_symm_comp_overlapLeftEmbedding
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T13:05:03.229744+00:00
-- url     : https://prove2.me/theorems/022fea86-c111-4c31-b601-1ba1006b475b
-- title:
--   BPTCommuting Projector Model: unitary LTensor symm comp overlap Left Embedding
-- statement:
--   Tensoring a unitary on the overlap factor carries a fixed-left embedding to
--   the corresponding embedding before transport.  This makes the coefficient
--   calculation for an isotypic block an equality of operators, not merely an
--   equality of matrix elements.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/InteractionAlgebra.lean#L1248-L1259
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/InteractionAlgebra.lean#L1248-L1259

import Definitions.hex_ef.hex_ef.Def_QEC_Bounds_GeometricLocalityTradeoff_Model
import Definitions.hex_8f.hex_5b.Def_QEC_Semantics_ErrorCorrection_QuditNoInformation
import Definitions.hex_f5.hex_96.Def_QEC_Semantics_ErrorCorrection_ReferenceDecoupling
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.Semisimple
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Definitions.hex_61.hex_39.Def_QEC_Bounds_BPTDisentangling_InteractionAlgebra
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]

theorem QEC.Bounds.BPTCommutingProjectorModel.unitaryLTensor_symm_comp_overlapLeftEmbedding
    {A H K : Type u}
    [NormedAddCommGroup A] [InnerProductSpace Complex A] [Semantics.FiniteQuantumSystem A]
    [NormedAddCommGroup H] [InnerProductSpace Complex H] [Semantics.FiniteQuantumSystem H]
    [NormedAddCommGroup K] [InnerProductSpace Complex K] [Semantics.FiniteQuantumSystem K]
    (U : Semantics.UnitaryTransport H K) (a : A) :
    (unitaryLTensor A U).symm.toLinearEquiv.toLinearMap.comp
      (overlapLeftEmbedding A K a) =
        (overlapLeftEmbedding A H a).comp U.symm.toLinearEquiv.toLinearMap := by sorry
