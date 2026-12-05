-- Prove2me | solution 1 for GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan.ext_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:30:18.964277+00:00
-- url     : https://prove2.me/submissions/ffb3bc6a-d37c-4b0f-9f05-523220f504d4

import Mathlib
import Definitions.hex_66.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_RealTB
import Definitions.hex_c9.hex_df.Def_Formalism_LocalToGlobal_IndefiniteReal_RealPins
import Definitions.hex_b9.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealRec
import Definitions.hex_d3.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NMjT
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_ab.hex_d9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SemilinearExtensionBases
import Definitions.hex_fe.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FractionalBaseInclusion
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisTensor
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FractionFieldEmbeddingCompat
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_6a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsFurther
import Definitions.hex_f1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeFamilyAdoptionSecond
import Theorems.hex_8f.hex_b0.Thm_GroupAverageFixedPoints_GlobalTheory_CompanionTheory_LatSpan_ext_add
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
namespace GroupAverageFixedPoints
section
noncomputable section
open scoped TensorProduct
open Module
namespace GlobalTheory.CompanionTheory.LatSpan
section Ext
variable {O K K'' Fm : Type} [CommRing O] [Field K] [Algebra O K] [IsFractionRing O K]
  [Field K''] [Algebra O K''] [Algebra K K''] [IsScalarTower O K K'']
  [AddCommGroup Fm] [Module K Fm] [Module O Fm] [IsScalarTower O K Fm]
private theorem portHelper2a888fd2265b : ext O K'' (0 : Module.End K Fm) = 0 := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro x m
  simp
end Ext
end GlobalTheory.CompanionTheory.LatSpan
end
end
end GroupAverageFixedPoints
end


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroupAverageFixedPoints
noncomputable section
open scoped TensorProduct
open Module
open GroupAverageFixedPoints.GlobalTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan
variable {O K K'' Fm : Type} [CommRing O] [Field K] [Algebra O K] [IsFractionRing O K]
  [Field K''] [Algebra O K''] [Algebra K K''] [IsScalarTower O K K'']
  [AddCommGroup Fm] [Module K Fm] [Module O Fm] [IsScalarTower O K Fm]

theorem solution {ι : Type} (s : Finset ι) (A : ι → Module.End K Fm) :
    ext O K'' (∑ i ∈ s, A i) = ∑ i ∈ s, ext O K'' (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using GroupAverageFixedPoints.GlobalTheory.CompanionTheory.LatSpan.portHelper2a888fd2265b
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ext_add, ih]
