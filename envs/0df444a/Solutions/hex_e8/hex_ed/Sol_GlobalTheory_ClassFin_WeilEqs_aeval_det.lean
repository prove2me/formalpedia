-- Prove2me | solution 1 for GlobalTheory.ClassFin.WeilEqs.aeval_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:02:34.400345+00:00
-- url     : https://prove2.me/submissions/690a309a-1851-49ac-81c5-d2cdd1b328a3

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_39.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CoordsLeftMulMatrixConstBaseChangeStatement
import Definitions.hex_ec.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRationalCoordPolynomialBaseChangeStatement
import Definitions.hex_b7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RestrictScalarsMatrixOfBasisHomInjectiveIsUnitStatement
import Definitions.hex_c0.hex_13.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRationalEquationsWeilRestriction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.WeilEqs
variable {κ β R : Type} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [CommRing R] [Algebra ℚ R]
namespace GlobalTheory.ClassFin.WeilEqs
theorem _root_.solution (y : Matrix ((κ × β) ⊕ Unit) ((κ × β) ⊕ Unit) R) :
    MvPolynomial.aeval (fun ij : ((κ × β) ⊕ Unit) × ((κ × β) ⊕ Unit) => y ij.1 ij.2)
      ((gen ((κ × β) ⊕ Unit)).toBlocks₁₁.det) = y.toBlocks₁₁.det := by
  rw [AlgHom.map_det]
  congr 1
  ext p q
  simp [gen, Matrix.toBlocks₁₁]
end GlobalTheory.ClassFin.WeilEqs
