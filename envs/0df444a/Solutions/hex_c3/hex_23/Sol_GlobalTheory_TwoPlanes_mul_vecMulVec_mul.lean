-- Prove2me | solution 1 for GlobalTheory.TwoPlanes.mul_vecMulVec_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:56:55.451844+00:00
-- url     : https://prove2.me/submissions/4c2f6701-0bbc-4f08-8837-95f24ab553c4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_9a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBaseChangeMatrix
import Definitions.hex_b6.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticExtensionSymplecticCoordinates
import Definitions.hex_91.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanesDoubleRestrictionModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
noncomputable section
open GlobalTheory GlobalTheory.TwoPlanes
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {n₁ d₁ : ℕ}
namespace GlobalTheory.TwoPlanes
theorem _root_.solution {α α' β β' : Type} [Fintype α] [Fintype β] (Q : Matrix α' α S) (Q' : Matrix β' β S)
    (a : α → S) (b : β → S) : Q * Matrix.vecMulVec a b * Q'ᵀ = Matrix.vecMulVec (Q *ᵥ a) (Q' *ᵥ b) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
end GlobalTheory.TwoPlanes
