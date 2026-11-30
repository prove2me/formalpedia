-- Prove2me | solution 1 for GlobalTheory.WeierstrassCurve.existsUnique_eq_const_mul_secPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:11:39.794697+00:00
-- url     : https://prove2.me/submissions/08e661f2-6a5b-44e3-b19b-94c4030031ec

import Mathlib
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_54.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_SpecMapAwayFnEquivAwayChart
import Definitions.hex_52.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulOriginSec
import Theorems.hex_ef.hex_9a.Thm_GlobalTheory_LB_appLE_injective_of_isIso
import Theorems.hex_a3.hex_7f.Thm_GlobalTheory_WeierstrassCurve_existsUnique_eq_const_mul_originSec
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus RelAmple powOver)
open GlobalTheory.TangentOrigin GlobalTheory.LBGerm
open GlobalTheory
open GlobalTheory.WeierstrassCurve
open LB
variable {R : Type} [CommRing R] (W : WeierstrassCurve R)
namespace GlobalTheory.WeierstrassCurve
theorem _root_.solution {R' : Type} [CommRing R'] {f : R →+* R'} {Y : Scheme.{0}}
    {φ : Y ⟶ scheme W} {p : Y ⟶ Sp R'} (H : IsPullback φ p (toSpec W) (spMap f))
    (s : ((originLB W).pull φ).Sec) :
    ∃! c : R', ∀ j, s.f j = constFn p _ c * (Cartier.secPull (originSec W) φ).f j := by
  let e : scheme (W.map f) ⟶ Y := ((isPullback_mapHom W f rfl).isoIsPullback _ _ H).hom
  have e₁ : e ≫ φ = mapHom W f rfl := IsPullback.isoIsPullback_hom_fst _ _ _ _
  have e₂ : e ≫ p = toSpec (W.map f) := IsPullback.isoIsPullback_hom_snd _ _ _ _
  have hU : ∀ i : Bool, (originLB (W.map f)).U i = e ⁻¹ᵁ ((originLB W).pull φ).U (fun _ => i) :=
    fun i => by
      refine (mapHom_preimage_originLB_U W f rfl i).symm.trans ?_
      rw [← e₁]
      exact congrArg (e ⁻¹ᵁ ·) (Cartier.pull_U (originLB W) φ fun _ => i).symm
  let a : ChartPull (originLB (W.map f)) ((originLB W).pull φ) e :=
    { idx := fun i _ => i
      le := fun i => (hU i).le
      g := fun y i j hi hj => ((chartPullOriginLB W f rfl).g y i j hi hj).trans (by
        rw [gm_pull_g _ φ e y _ _ ((hU i).le hi) ((hU j).le hj), e₁]
        rfl) }
  have key : ∀ (c : R') (i : Bool), (e.appLE _ _ (hU i).le).hom
      (constFn p _ c * (Cartier.secPull (originSec W) φ).f (fun _ => i)) =
      constFn (toSpec (W.map f)) _ c * (originSec (W.map f)).f i := fun c i => fn_ext fun y hy => by
    have hy' := (hU i).le hy
    rw [gs_appLE e _ _ _ (𝟙 _) y hy, Category.id_comp, gs_mul e y _ hy', gs_mul _ y _ hy,
      gs_constFn p _ e y hy', gs_constFn _ _ _ y hy, e₂, Category.id_comp,
      ← gs_mapHom_originSec W f rfl i y hy, ← e₁]
    exact congrArg _ ((gs_res e y _ hy' _).trans (gs_pull e φ y _ (mem_pull.1 hy') _))
  refine (existsUnique_congr fun c => ?_).1
    (existsUnique_eq_const_mul_originSec (W.map f) (chartSec a s))
  exact ⟨fun hc j => appLE_injective_of_isIso e (hU (j ⟨⟩)) ((hc (j ⟨⟩)).trans (key c (j ⟨⟩)).symm),
    fun hc i => (congrArg (e.appLE _ _ (hU i).le).hom (hc fun _ => i)).trans (key c i)⟩
end GlobalTheory.WeierstrassCurve
