-- Prove2me | solution 1 for GlobalTheory.FlagBundle.Transfer.val_map_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:31:29.905597+00:00
-- url     : https://prove2.me/submissions/00a916d1-e290-4dad-b55c-d17b5a0b35d8

import Mathlib
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_f9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointCarriesFrameFlagsTransferBetweenFlagBundles
import Theorems.hex_d8.hex_88.Thm_GlobalTheory_FlagBundle_Transfer_sp_specializes
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_0a.hex_6c.Thm_GlobalTheory_FlagBundle_Par_map_mul_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.Transfer
variable {ι : Type} {m : ι → ℕ}
variable {F : Type} [Field F]
namespace GlobalTheory.FlagBundle.Transfer
theorem _root_.solution {Y : Var F} {K : Type} [Field K] (p : Sp K ⟶ Y.X) {k k' : ι → ℕ} {g g' : Mat m Y.Fn}
    (hg : Par k ((ratOf Y).O (p (IsLocalRing.closedPoint K))).toSubring g)
    (hg' : Par k' ((ratOf Y).O (p (IsLocalRing.closedPoint K))).toSubring g') :
    (g * g').map ((ratOf Y).val p) = g.map ((ratOf Y).val p) * g'.map ((ratOf Y).val p) :=
  hg.map_mul_of hg' _ (RatModel.valHomOf p _ (sp_specializes p)) fun _ => rfl
end GlobalTheory.FlagBundle.Transfer
