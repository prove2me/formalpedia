-- Prove2me | solution 1 for GlobalTheory.MatrixBundle.form_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:21:30.900189+00:00
-- url     : https://prove2.me/submissions/57f4414f-5a66-42d4-a1ed-acc16af25f3b

import Mathlib
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_6a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLinComb
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Theorems.hex_18.hex_1d.Thm_GlobalTheory_MatrixBundle_form_add
import Theorems.hex_61.hex_f8.Thm_GlobalTheory_MatrixBundle_form_transpose
import Theorems.hex_f3.hex_9d.Thm_GlobalTheory_MatrixBundle_form_mul_left
import Theorems.hex_6e.hex_36.Thm_GlobalTheory_MatrixBundle_form_mul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.MatrixBundle
variable {H M : Type*} [CommGroup H] [AddCommGroup M] {n : ℕ}
variable {B : H → H → M} (hB : ∀ x x' y, B (x * x') y = B x y + B x' y) (hs : ∀ x y, B x y = B y x)
include hB hs
namespace GlobalTheory.MatrixBundle
theorem _root_.solution (W : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → H) :
    form B W (x * y) (x * y) = form B W x x + form B W y y + form B (W + W.transpose) x y := by
  rw [form_mul_left hB, form_mul_right hB hs, form_mul_right hB hs, form_add, form_transpose hs]
  abel
end GlobalTheory.MatrixBundle
