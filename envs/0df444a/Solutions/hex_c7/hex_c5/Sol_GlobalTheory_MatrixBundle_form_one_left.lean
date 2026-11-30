-- Prove2me | solution 1 for GlobalTheory.MatrixBundle.form_one_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:22:36.476866+00:00
-- url     : https://prove2.me/submissions/5b0b9d82-380b-4ac4-9245-842bbbe6f81d

import Mathlib
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_6a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLinComb
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Theorems.hex_67.hex_06.Thm_GlobalTheory_MatrixBundle_one_left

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
include hB
namespace GlobalTheory.MatrixBundle
theorem _root_.solution (W : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → H) : form B W 1 y = 0 := by
  simp only [form, Pi.one_apply, one_left hB, smul_zero, Finset.sum_const_zero]
end GlobalTheory.MatrixBundle
