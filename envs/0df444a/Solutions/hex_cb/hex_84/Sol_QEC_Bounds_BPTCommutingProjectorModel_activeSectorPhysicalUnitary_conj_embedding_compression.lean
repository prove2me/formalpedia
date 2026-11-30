-- Prove2me | solution 1 for QEC.Bounds.BPTCommutingProjectorModel.activeSectorPhysicalUnitary_conj_embedding_compression
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T20:55:55.766033+00:00
-- url     : https://prove2.me/submissions/0380ab8d-fc4b-46d9-8961-70a92f71d522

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
import Theorems.hex_45.hex_b3.Thm_QEC_Bounds_BPTCommutingProjectorModel_unitaryTransport_conj_embedding_compression_of_intertwines
import Theorems.hex_39.hex_15.Thm_QEC_Bounds_BPTCommutingProjectorModel_activeSectorPhysicalUnitary_intertwines_embedding

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
namespace QEC.Bounds.BPTCommutingProjectorModel
theorem _root_.solution
    {B C WB NB WC NC : Type u} [NormedAddCommGroup B] [InnerProductSpace Complex B]
    [Semantics.FiniteQuantumSystem B] [NormedAddCommGroup C] [InnerProductSpace Complex C]
    [Semantics.FiniteQuantumSystem C] [NormedAddCommGroup WB] [InnerProductSpace Complex WB]
    [Semantics.FiniteQuantumSystem WB] [NormedAddCommGroup NB] [InnerProductSpace Complex NB]
    [Semantics.FiniteQuantumSystem NB] [NormedAddCommGroup WC] [InnerProductSpace Complex WC]
    [Semantics.FiniteQuantumSystem WC] [NormedAddCommGroup NC] [InnerProductSpace Complex NC]
    [Semantics.FiniteQuantumSystem NC] (SB : Submodule Complex B) (SC : Submodule Complex C)
    (UB : Semantics.UnitaryTransport SB (Semantics.CompositeSystem WB NB))
    (UC : Semantics.UnitaryTransport SC (Semantics.CompositeSystem WC NC))
    (U : Semantics.UnitaryTransport (Semantics.CompositeSystem NB WC)
      (Semantics.CompositeSystem NB WC))
    (P : Semantics.Operator (Semantics.CompositeSystem SB SC)) :
    (activeSectorPhysicalUnitary SB SC UB UC U).conjOperator
        ((submoduleTensorEmbedding SB SC).toLinearMap.comp
          (P.comp (LinearMap.adjoint (submoduleTensorEmbedding SB SC).toLinearMap))) =
      (submoduleTensorEmbedding SB SC).toLinearMap.comp
        (((conjugateUnitaryTransport
          (activeSectorCoordinateTransport SB SC UB UC)
          (unitaryLTensor WB (unitaryRTensor U NC))).conjOperator P).comp
          (LinearMap.adjoint (submoduleTensorEmbedding SB SC).toLinearMap)) := by
  apply unitaryTransport_conj_embedding_compression_of_intertwines
  exact activeSectorPhysicalUnitary_intertwines_embedding SB SC UB UC U
end QEC.Bounds.BPTCommutingProjectorModel
