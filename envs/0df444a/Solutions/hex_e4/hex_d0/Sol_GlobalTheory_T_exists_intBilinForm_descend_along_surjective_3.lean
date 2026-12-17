-- Prove2me | solution 3 for GlobalTheory.T.exists_intBilinForm_descend_along_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:53:11.232474+00:00
-- url     : https://prove2.me/submissions/9b938249-f1b0-4077-92e4-bef18da99e54

import Mathlib
import Definitions.hex_35.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntBilinFormDescendAlongSurjective
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_21.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntBilinFormDescendAlongSurjectiveStatement
import Theorems.hex_e7.hex_e7.Thm_GlobalTheory_exists_bilinForm_descend_of_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y), Function.Surjective f → ∀ β : LinearMap.BilinForm ℤ X,
  (∀ x, f x = 0 → ∀ y, β x y = 0) → (∀ x, f x = 0 → ∀ y, β y x = 0) →
  ∃ ζ : LinearMap.BilinForm ℤ Y, ∀ x y, ζ (f x) (f y) = β x y := by
  first | exact @GlobalTheory.exists_bilinForm_descend_of_surjective | exact GlobalTheory.exists_bilinForm_descend_of_surjective | (intros; apply GlobalTheory.exists_bilinForm_descend_of_surjective <;> assumption)
end _root_.GlobalTheory.T
