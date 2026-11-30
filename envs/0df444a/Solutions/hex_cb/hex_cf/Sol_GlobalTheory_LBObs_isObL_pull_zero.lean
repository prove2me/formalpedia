-- Prove2me | solution 1 for GlobalTheory.LBObs.isObL_pull_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:37:28.399374+00:00
-- url     : https://prove2.me/submissions/ad583660-bb63-4073-b08a-d8df36df845d

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsObUNeZero
import Definitions.hex_7e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResPullURes
import Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsSquareZeroPresentedScheme
import Definitions.hex_00.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleObstructionZeroOfRestriction
import Theorems.hex_01.hex_af.Thm_GlobalTheory_LBObsZero_isBas_pG
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_6c.hex_8b.Thm_GlobalTheory_LBObs_Model_isCoc_of_isFrame
import Theorems.hex_fb.hex_d4.Thm_GlobalTheory_LBObs_Model_isFrame_ch
import Theorems.hex_ab.hex_17.Thm_GlobalTheory_LBObs_isFrame_pull
import Theorems.hex_9c.hex_c6.Thm_GlobalTheory_Obs_Model_exists_isSig
import Theorems.hex_a8.hex_ac.Thm_GlobalTheory_PresCharts_appLE_chartSec
import Theorems.hex_b7.hex_01.Thm_GlobalTheory_PresCharts_le_preimage_chartOpen
import Theorems.hex_1c.hex_3a.Thm_GlobalTheory_PresCharts_res_chartSec
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory.LBObsZero
namespace GlobalTheory.LBObs
theorem _root_.solution : ∀ (R R₀ : Type) [CommRing R] [CommRing R₀] (I : Ideal R) (hI : I ^ 2 = 0) (π : R →+* R₀) (hπ : Function.Surjective π) (hk : RingHom.ker π = I) (R₁ : Type) [CommRing R₁] [Algebra R₀ R₁] (α : Aug I π R₁) (X₀ : Scheme.{0}) (s₀ : X₀ ⟶ Sp R₀) (S : Sys I π s₀) (X : Scheme.{0}) (s : X ⟶ Sp R) (i : X₀ ⟶ X) (P : S.Presents s i) (L : LB X), IsPullback i s₀ s (spMap π) → L.IsLB → IsObL S α (L.pull i) 0 := by
  intro R R₀ _ _ I hI π hπ hk R₁ _ _ α X₀ s₀ S X s i P L h hL
  have hH : ∀ T : PCh P L, opOf (pG P L) T ≤ i ⁻¹ᵁ opOf (GlobalTheory.LBObs.Model.chG L) ((pH P L).obj T) :=
    fun T ↦ GlobalTheory.PresCharts.le_preimage_chartOpen P _
  let w : ∀ (T T' : GlobalTheory.LBObs.Model.Ch L) (_ : T ⟶ T'), Γ(X, opOf (GlobalTheory.LBObs.Model.chG L) T')ˣ :=
    fun T T' a ↦ res (le_inf T'.2 ((opOf_le (GlobalTheory.LBObs.Model.chG L) a).trans T.2)) (L.g T'.1.2 T.1.2)
  have hw : IsFrame L _ _ w := GlobalTheory.LBObs.Model.isFrame_ch hL
  have hfr := isFrame_pull X _ _ _ L w X₀ i (PCh P L) (opOf (pG P L)) (opOf_le (pG P L)) (pH P L) hH hw
  have hcoc := GlobalTheory.LBObs.Model.isCoc_of_isFrame hL hw
  choose σ hσ using fun T ↦ GlobalTheory.Obs.Model.exists_isSig hI hπ α (((ofSys S).restrict (pG P L)).p T)
    (Pre.semi _ T) (Pre.surj _ T) (Pre.ker _ T)
  refine ⟨PCh P L, inferInstance, inferInstance, pG P L, isBas_pG hI P hL, _, hfr, ?_⟩
  rw [map_zero]
  refine ⟨fun T T' a ↦ Units.map (GlobalTheory.PresCharts.chartSec P ((pG P L).obj T')).hom.toMonoidHom (w _ _ ((pH P L).map a)),
    σ, 0, fun T T' a ↦ ?_, hσ, (map_zero _).symm, fun T T' T'' a b ↦ ⟨map_zero _, ?_⟩⟩
  · have := congrArg (fun f ↦ f.hom (w _ _ ((pH P L).map a)).val)
      (GlobalTheory.PresCharts.appLE_chartSec P ((pG P L).obj T') (hH T'))
    exact this.symm
  · have e0 : (0 : Z2 (ext R₁ ((pG P L) ⋙ OAff s₀))).1 T T' T'' a b = 0 := rfl
    rw [e0, map_zero, add_zero, _root_.one_mul]
    have e1 := hcoc ((pH P L).map a) ((pH P L).map b)
    rw [← Functor.map_comp] at e1
    have e2 := congrArg (fun f ↦ f.hom (w _ _ ((pH P L).map a)).val)
      (GlobalTheory.PresCharts.res_chartSec P ((pG P L).map b))
    show (mp S.F ((pG P L).map b)) ((GlobalTheory.PresCharts.chartSec P ((pG P L).obj T')).hom (w _ _ ((pH P L).map a)).val) *
        (GlobalTheory.PresCharts.chartSec P ((pG P L).obj T'')).hom (w _ _ ((pH P L).map b)).val =
      (GlobalTheory.PresCharts.chartSec P ((pG P L).obj T'')).hom (w _ _ ((pH P L).map (a ≫ b))).val
    rw [e1, Units.val_mul]
    erw [map_mul]
    congr 1
    exact e2.symm
end GlobalTheory.LBObs
