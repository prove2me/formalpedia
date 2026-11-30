-- Prove2me | solution 1 for GlobalTheory.SecGlue.Red.isRed_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T20:53:33.8552+00:00
-- url     : https://prove2.me/submissions/b9be1f66-aa03-482c-9b9e-185325db16c5

import Mathlib
import Definitions.hex_04.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCombIn
import Definitions.hex_94.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayMapEqOfRed
import Theorems.hex_62.hex_ae.Thm_GlobalTheory_SecGlue_Red_spMap_id
import Theorems.hex_09.hex_8c.Thm_GlobalTheory_SecGlue_Red_isRed_of_away

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SecGlue GlobalTheory.SecGlue.Red
variable {R R₀ : Type} [CommRing R] [CommRing R₀]
namespace GlobalTheory.SecGlue.Red
theorem _root_.solution (π : R →+* R₀) (hπ : Function.Surjective π) {Y : Scheme.{0}}
    (g₀ : Sp R₀ ⟶ Y) (a : R) (u : Sp (Localization.Away a) ⟶ Y)
    (hu : spMap (Localization.awayMap π a) ≫ u =
      spMap (algebraMap R₀ (Localization.Away (π a))) ≫ g₀) :
    IsRed π hπ g₀ (Localization.Away a) u := by
  have := isRed_of_away π hπ g₀ a u hu (Localization.Away a) (RingHom.id _) rfl
  rwa [spMap_id, Category.id_comp] at this
end GlobalTheory.SecGlue.Red
