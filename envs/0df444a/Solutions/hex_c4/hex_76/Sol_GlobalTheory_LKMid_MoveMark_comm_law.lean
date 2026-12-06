-- Prove2me | solution 1 for GlobalTheory.LKMid.MoveMark.comm_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:45:11.309484+00:00
-- url     : https://prove2.me/submissions/7666b6dd-09f0-4374-ad6e-f10291f55d87

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_a4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruentStatement
import Definitions.hex_8e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairHermitianFormInvertibleSimilitudeStatement
import Definitions.hex_df.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedSimilitudePairMinpolyRootsNormSqEqStatement
import Definitions.hex_54.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealSubfieldNegativeTwoPlacesNormEverywherStatement
import Definitions.hex_52.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedRootRealSignatureOne
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenbasisPsiInfinitePlaceDistinctRootsStatement
import Definitions.hex_00.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmFieldConjExtendsOfAdjoinAbsSqStatement
import Definitions.hex_1d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicUnitCarryingFormToNormMultipleStatement
import Definitions.hex_9f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzIsogenyClassPointSumCompMulEquiv
import Definitions.hex_55.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPairTermEqPointSumAnyTrivialisationStatement
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTripleTrivialOverRealsOfGramCongruentStatement
import Definitions.hex_2c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalCongrOfSimilitudeDistinctEigenvaluStatement
import Definitions.hex_e6.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalSignOfPositiveEigenvectorOnePositiveStatement
import Definitions.hex_b9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoveMarkOfIrreducible
import Theorems.hex_4b.hex_63.Thm_GlobalTheory_LKMid_MoveMark_gen_ind
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid GlobalTheory.LKMid.MoveMark
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
variable {M : Type} [Field M] [NumberField M] [Algebra G.F M]
omit [NumberField M]
namespace GlobalTheory.LKMid.MoveMark
theorem _root_.solution (γ : G.C) (pb : PowerBasis G.F M) (j : M →ₐ[G.F] G.C) (hj : j pb.gen = γ) (y : G.C)
    (hy : y * γ = γ * y) (m : M) : y * j m = j m * y := by
  refine gen_ind pb (fun m => y * j m = j m * y) ?_ ?_ ?_ ?_ m
  · show y * j pb.gen = j pb.gen * y
    rw [hj, hy]
  · intro x
    show y * j (algebraMap G.F M x) = j (algebraMap G.F M x) * y
    rw [j.commutes, Algebra.commutes]
  · intro a b ha hb
    show y * j (a + b) = j (a + b) * y
    rw [map_add, mul_add, add_mul, ha, hb]
  · intro a b ha hb
    show y * j (a * b) = j (a * b) * y
    rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
end GlobalTheory.LKMid.MoveMark
