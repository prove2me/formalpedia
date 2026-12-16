-- Prove2me | solution 1 for GlobalTheory.CarrySpec.upper_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:33:41.130478+00:00
-- url     : https://prove2.me/submissions/453c083f-7f72-40c6-b033-3c02f85bbc76

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_4f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriesFlagsIffAdaptedFrameAtImage
import Definitions.hex_d8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperTriangularMul
import Definitions.hex_28.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpecOfAnypoint
import Theorems.hex_1a.hex_77.Thm_GlobalTheory_UpperTriangularMul_upperTriangular_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open GlobalTheory GlobalTheory.CarrySpec
namespace GlobalTheory.CarrySpec
theorem _root_.solution {n : ℕ} {R : Type} [CommRing R] {M N : Matrix (Fin n) (Fin n) R}
    (hM : ∀ a i, i < a → M a i = 0) (hN : ∀ a i, i < a → N a i = 0) :
    (∀ a i, i < a → (M * N) a i = 0) ∧ ∀ i, (M * N) i i = M i i * N i i := by
  first
  | exact @_root_.GlobalTheory.UpperTriangularMul.upperTriangular_mul
  | exact _root_.GlobalTheory.UpperTriangularMul.upperTriangular_mul
  | (apply _root_.GlobalTheory.UpperTriangularMul.upperTriangular_mul <;> assumption)
  | (intros; apply _root_.GlobalTheory.UpperTriangularMul.upperTriangular_mul <;> assumption)
  | (intros; apply @_root_.GlobalTheory.UpperTriangularMul.upperTriangular_mul <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.UpperTriangularMul.upperTriangular_mul ..)
end GlobalTheory.CarrySpec
