-- Prove2me | solution 1 for QEC.Coding.DistanceBalancingSubsystem.balancedSubsystemData_dressedZDistanceAtLeast_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T08:51:27.580998+00:00
-- url     : https://prove2.me/submissions/79a49af9-ba07-423b-97d8-3a0d9c2ee82f

import Definitions.hex_55.hex_80.Def_QEC_Coding_CodeReduction_DistanceBalancing_Subsystem
import Definitions.hex_f1.hex_b4.Def_QEC_Coding_HypergraphProduct_Dimension_Formula
import Definitions.hex_b5.hex_6e.Def_QEC_Coding_CodeReduction_DistanceBalancing_SubsystemDimension
import Theorems.hex_c2.hex_e8.Thm_QEC_Coding_DistanceBalancingSubsystem_productDressedZDistanceAtLeast_mul
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.DistanceBalancingSubsystem
open QEC.Coding
open QEC.Coding.DistanceBalancing
open scoped TensorProduct
universe u v
variable {xZero xOne xTwo classicalBit classicalCheck : Type u}
variable [Fintype xZero] [DecidableEq xZero]
variable [Fintype xOne] [DecidableEq xOne]
variable [Fintype xTwo] [DecidableEq xTwo]
variable [Fintype classicalBit] [DecidableEq classicalBit]
variable [Nonempty classicalBit]
variable [Fintype classicalCheck] [DecidableEq classicalCheck]
variable {LogicalZ LogicalX : Type v}
variable [AddCommGroup LogicalZ] [Module (ZMod 2) LogicalZ]
variable [AddCommGroup LogicalX] [Module (ZMod 2) LogicalX]
variable [Module.Finite (ZMod 2) LogicalZ]
variable [Module.Finite (ZMod 2) LogicalX]
variable (SD : SubsystemCSSData xZero xOne xTwo LogicalZ LogicalX)
variable (Y : Word (ZMod 2) classicalBit →ₗ[ZMod 2]
  Word (ZMod 2) classicalCheck)
variable (S : Matrix classicalBit classicalCheck (ZMod 2))
namespace QEC.Coding.DistanceBalancingSubsystem
theorem _root_.solution
    (hS : IsClassicalRightInverse (productData SD Y) S)
    {dSource dClassical : Nat}
    (hSource : SD.DressedZDistanceAtLeast dSource)
    (hClassical : ClassicalDistanceAtLeast
      (productData SD Y).classicalBoundary dClassical) :
    (balancedSubsystemData SD Y S hS).DressedZDistanceAtLeast
      (dClassical * dSource) := by
  intro z hz hLogical
  apply productDressedZDistanceAtLeast_mul SD Y hSource hClassical z hz
  intro hSlices
  apply hLogical
  change productHomologyProjection SD Y
      ((DistanceBalancing.chainComplex
        (productData SD Y)).middleBoundaryInCycles.mkQ ⟨z, hz⟩) = 0
  rw [productHomologyProjection, LinearMap.comp_apply]
  have hMap : selectedHomologySliceMap SD Y
      ((DistanceBalancing.chainComplex
        (productData SD Y)).middleBoundaryInCycles.mkQ ⟨z, hz⟩) = 0 := by
    funext a
    change sourceHomologyProjection SD Y
        (sourceHomologySlice (productData SD Y) z hz a) = 0
    exact congrFun hSlices a
  rw [hMap, map_zero]
end QEC.Coding.DistanceBalancingSubsystem
