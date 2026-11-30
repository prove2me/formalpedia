-- Prove2me | solution 1 for GlobalTheory.MatrixBundle.form_single_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:21:38.612372+00:00
-- url     : https://prove2.me/submissions/160b9a47-feff-4749-8347-782f97726351

import Mathlib
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_6a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLinComb
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Theorems.hex_67.hex_06.Thm_GlobalTheory_MatrixBundle_one_left
import Theorems.hex_3f.hex_90.Thm_GlobalTheory_BilinCalc_map_prod_zpow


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
theorem _root_.solution (W : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → H) (v : Fin n) (y : H) :
    form B W x (Pi.mulSingle v y) = B (∏ u, x u ^ W u v) y := by
  rw [BilinCalc.map_prod_zpow (fun z => B z y) (fun a b => hB a b y), form, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single v (fun b _ hb => by rw [Pi.mulSingle_eq_of_ne hb, hs, one_left hB, smul_zero]) (by simp),
    Pi.mulSingle_eq_same]
end GlobalTheory.MatrixBundle
