-- Prove2me | solution 1 for GlobalTheory.IotaAdditive.val_eq_of_app_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:07:03.389377+00:00
-- url     : https://prove2.me/submissions/dd01eaf7-3e5b-44bb-b8d4-ff5233a1eada

import Mathlib
import Definitions.hex_72.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SameUnifRefl
import Definitions.hex_32.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatIsoUnitGenerator
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_FlatTorsionIsomorphism
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_57.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IotaPointsAdditive
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorsionFormCompare
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IotaAdditive
open ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.IotaAdditive
theorem _root_.solution {X Y Y' : Scheme.{0}} {L : LB X} (hL : L.IsLB) {K K' : Type} [Fintype K] [Fintype K']
    {φ : K → (Y ⟶ X)} {ε : K → ℤ} {φ' : K' → (Y ⟶ X)} {ε' : K' → ℤ} (h : Y' ⟶ Y)
    (hinj : ∀ U, Function.Injective (h.app U).hom) (t : LB.Gen (LB.LinComb L φ ε))
    (t' : LB.Gen (LB.LinComb L φ' ε')) (hF : FormEq φ ε φ' ε') (ht : t.IsGen) (ht' : t'.IsGen)
    (H : ∀ y J, Good L y J → val t h y J = val t' h y J) {Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z) (J)
    (hJ : Good L z J) : val t r z J = val t' r z J := by
  obtain ⟨u, hu, hv⟩ := exists_gen hL hF t ht
  have e : ∀ j, u.s j = t'.s j := fun j => Units.ext (hinj _ (fn_ext fun y hy => by
    choose I hI using fun χ : Y' ⟶ X => exists_chart hL (χ y)
    have hI' : Good L y I := hI
    have hy' : h y ∈ LB.wchart L φ' j := hy
    refine (gs_pull (𝟙 _) h y (LB.wchart L φ' j) hy' _).trans
      (Eq.trans ?_ (gs_pull (𝟙 _) h y (LB.wchart L φ' j) hy' _).symm)
    rw [Category.id_comp]
    refine (gs_unit h y _ hy' _).trans (Eq.trans (congrArg Units.val ?_) (gs_unit h y _ hy' _).symm)
    exact (gen_trans hu h y hy' (hI'.mem φ' h)).trans ((congrArg _ ((hv _ h y I hI').trans (H y I hI'))).trans
      (gen_trans ht' h y hy' (hI'.mem φ' h)).symm)))
  rw [← hv Z r z J hJ]
  exact congrArg (gm r z _) (e _)
end GlobalTheory.IotaAdditive
