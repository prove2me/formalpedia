-- Prove2me | solution 1 for GlobalTheory.SmallJets.sval_pull_of_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:02:00.952303+00:00
-- url     : https://prove2.me/submissions/b7f52f69-4fca-4559-a655-e78cbd5f66a7

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_82.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_UnivChartLoc
import Definitions.hex_b6.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCombinationStrictMinMod
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFamilyOfStrictMin
import Definitions.hex_de.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemBasicOpenOfIsUnit
import Definitions.hex_17.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KerJetAugEqSpanTorusUnionQuotient
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_b4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCharactersSpanJets
import Theorems.hex_60.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_pullSec
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val
import Theorems.hex_22.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_genSec
import Theorems.hex_ad.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_pullSec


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SmallJets
variable {X Y : Scheme.{0}} {L : LB X} {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
namespace GlobalTheory.SmallJets
theorem _root_.solution (hL : L.IsLB) {Z : Scheme.{0}} (s : LB.Sec (LB.LinComb L φ ε)) (m : Z ⟶ Y)
    (τ : LB.Gen (LB.LinComb L (fun k => m ≫ φ k) ε)) (hτ : τ.IsGen) (u : Γ(Z, ⊤))
    (h : ∀ z J, Good L z J → sval s m z J = gs (𝟙 Z) z ⊤ u * (val τ (𝟙 Z) z J).val)
    {W : Scheme.{0}} (g : W ⟶ Z) (w : W) {J} (hJ : Good L w J) :
    sval s (g ≫ m) w J = gs g w ⊤ u * (val τ g w J).val := by
  have key : ∀ {W : Scheme.{0}} (g : W ⟶ Z) (w : W) {J}, Good L w J →
      sval (SectionArithmetic.secCMul (V := ⊤) (fun _ => le_top) u (Geo.Tor.genSec τ hτ)) g w J = gs g w ⊤ u * (val τ g w J).val :=
    fun g w J hJ => (gs_mul g w _ (hJ.mem _ g) _ _).trans (congrArg₂ (· * ·) (gs_res g w _ (hJ.mem _ g) _)
      (sval_genSec τ hτ g w hJ))
  have e := sec_ext_val hL (s := SectionArithmetic.pullSec s m) (s' := SectionArithmetic.secCMul (V := ⊤) (fun _ => le_top) u (Geo.Tor.genSec τ hτ))
    fun z J hJ => by rw [SectionArithmetic.sval_pullSec s m _ z hJ, Category.id_comp, h z J hJ, key _ z hJ]
  rw [← SectionArithmetic.sval_pullSec s m g w hJ, ← key g w hJ]
  exact congrArg (gs g w _) (e _)
end GlobalTheory.SmallJets
