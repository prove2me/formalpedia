-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_V_pushStalk_smul_c326e647fc07
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:10:10.596685+00:00
-- url     : https://prove2.me/submissions/d8995d8e-d7d8-4f92-9780-6bce8149e4bb

import Definitions.hex_d4.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberEqGenericRankMulProjCurve
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_4c.hex_2e.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_RangeOfMemSupportPush
import Theorems.hex_8b.hex_cc.Thm_P2M_ChowFormHeightComparison__CF_V_pushStalk_germ_d1ca5e748b27
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.VB
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.V
variable {X Y : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i] (G : Y.Modules)
omit [IsClosedImmersion i]
namespace ChowFormHeightComparison₂.CF.V
theorem _root_.solution (y : Y) (r : X.presheaf.stalk (i y))
    (t : (((Scheme.Modules.pushforward i).obj G).presheaf.stalk (i y) :)) :
    pushStalk i G y (r • t) = i.stalkMap y r • pushStalk i G y t := by
  obtain ⟨U, hU, a, rfl⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨V, hVU, hV, s, rfl⟩ := Twist.exists_germ_eq_of_mem hU t
  rw [← X.presheaf.germ_res_apply (homOfLE hVU) (i y) hV a, ← QCoh.germ_smul, pushStalk_germ, pushStalk_germ,
    Scheme.Hom.germ_stalkMap_apply]
  exact QCoh.germ_smul (F := G) (U := i ⁻¹ᵁ V) y hV _ s
end ChowFormHeightComparison₂.CF.V
