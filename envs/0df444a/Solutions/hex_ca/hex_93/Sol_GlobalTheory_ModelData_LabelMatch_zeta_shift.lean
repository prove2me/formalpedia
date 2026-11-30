-- Prove2me | solution 1 for GlobalTheory.ModelData.LabelMatch.zeta_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:33:43.758925+00:00
-- url     : https://prove2.me/submissions/0ca9ebb9-d154-4781-84fa-e5e80eb632a1

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemsProportionalSeriesMatchTorsio
import Theorems.hex_b0.hex_56.Thm_GlobalTheory_Ex_WpPairing_wp_congr_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData
open GlobalTheory GlobalTheory.ModelData GlobalTheory.ModelData.LabelMatch
variable {O : Type} [CommRing O] {N : NumD O}
variable {La : Type} [AddCommGroup La] {EF : LinearMap.BilinForm ℤ La} {ζ : ℕ → Oˣ} {lab : ∀ k : ℕ, La → N.QT k}
namespace GlobalTheory.ModelData.LabelMatch
theorem _root_.solution (H : Labels N EF ζ lab) {k : ℕ} (hk : 0 < k) (x e y : La) :
    ζ k ^ EF (x + k • e) y = ζ k ^ EF x y := by
  rw [← H.2.2.2.2 k hk, ← H.2.2.2.2 k hk]
  exact WpPairing.wp_congr_left N ((H.2.1 k hk _ _).2 ⟨e, rfl⟩) _
end GlobalTheory.ModelData.LabelMatch
