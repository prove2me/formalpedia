-- Prove2me | solution 1 for GlobalTheory.ThetaSiegelRat.mul_diagCols_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:55:14.666638+00:00
-- url     : https://prove2.me/submissions/347b9aba-0b74-4bb7-a040-2b1c9437b3f5

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_d4.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumDiagonalIntegralRationalHeisenbergStatement
import Definitions.hex_e1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicModuleNormRationalUnitEqOneStatement
import Definitions.hex_70.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumDoubledWeilFixedDiagonalStabilizer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaSiegelRat
namespace GlobalTheory.ThetaSiegelRat
theorem _root_.solution {R : Type} [CommRing R] {a b : ℕ} (z : Matrix (Fin a) (Fin b) R) :
    z * (diagCols (Fin b) : Matrix (Fin b ⊕ Fin b) (Fin b) R)ᵀ = Matrix.fromCols z z := by
  rw [diagCols, Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.mul_fromCols, Matrix.mul_one]
end GlobalTheory.ThetaSiegelRat
