-- Prove2me | solution 1 for QEC.Distillation.KT19PrimeQuditCSS.u13Transport_symm_apply_basis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-09T10:42:46.259404+00:00
-- url     : https://prove2.me/submissions/0273211c-01ec-4b49-9bf2-1db8bd991353

import Definitions.hex_c5.hex_f2.Def_QEC_Distillation_Core_TransversalGate
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Definitions.hex_71.hex_4e.Def_QEC_Distillation_PrimeQuditProtocol_CubicCSS
import Theorems.hex_d0.hex_82.Thm_QEC_Distillation_EncodedCode_ImplementsLogicalGate_symm
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator



set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.KT19PrimeQuditCSS
open Semantics
open scoped BigOperators
universe u
attribute [local instance] QEC.Distillation.KT19PrimeQuditCSS.primeQuditRegisterLabelFintype
namespace QEC.Distillation.KT19PrimeQuditCSS
theorem _root_.solution (p : Nat) [NeZero p] (x : ZMod p) :
    (u13Transport p).symm (quditBasisKet p x) =
      phase p (-(x ^ 3)) • quditBasisKet p x := by
  classical
  ext label
  rw [u13Transport_symm_apply]
  by_cases hlabel : label = x
  · subst label
    simp [quditBasisKet, EuclideanSpace.basisFun_apply]
  · simp [quditBasisKet, EuclideanSpace.basisFun_apply, hlabel]
end QEC.Distillation.KT19PrimeQuditCSS
