-- Prove2me | solution 1 for GlobalTheory.MatrixBundle.form_subst_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:20:46.453511+00:00
-- url     : https://prove2.me/submissions/a7822133-04fa-4dc4-bb19-83966795b2dc

import Mathlib
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_6a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLinComb
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Theorems.hex_61.hex_f8.Thm_GlobalTheory_MatrixBundle_form_transpose
import Theorems.hex_0e.hex_ac.Thm_GlobalTheory_MatrixBundle_form_subst_right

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
theorem _root_.solution (W c : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → H) :
    form B W (fun u => ∏ j, x j ^ c u j) y = form B (c.transpose * W) x y := by
  rw [← form_transpose hs, form_subst_right hB hs, ← form_transpose hs, Matrix.transpose_mul,
    Matrix.transpose_transpose]
end GlobalTheory.MatrixBundle
