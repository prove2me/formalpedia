-- Prove2me | solution 1 for GlobalTheory.exists_sec_oneTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:25:05.473645+00:00
-- url     : https://prove2.me/submissions/c6a7242e-c605-462c-bef5-bd74b96ad0b6

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Theorems.hex_72.hex_9c.Thm_GlobalTheory_mem_wchart_oneTerm
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_63.hex_97.Thm_GlobalTheory_mem_nonzeroLocus_iff_isUnit
import Theorems.hex_db.hex_4e.Thm_GlobalTheory_nonzeroLocus_eq_of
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
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm
namespace GlobalTheory
theorem _root_.solution {X : Scheme.{0}} (L : LB X) {K K' : Type} [Fintype K] [Unique K] [Fintype K'] [Unique K']
    {e e' : ℤ} (he : e = e') (s : (LB.LinComb L (fun _ : K => 𝟙 X) (fun _ => e)).Sec) :
    ∃ s' : (LB.LinComb L (fun _ : K' => 𝟙 X) (fun _ => e')).Sec, nonzeroLocus s' = nonzeroLocus s ∧
      ∀ (x : X) (i : L.ι), x ∈ L.U i → gs (𝟙 X) x _ (s'.f fun _ => i) = gs (𝟙 X) x _ (s.f fun _ => i) := by
  subst he
  have le : ∀ j : K' → L.ι, LB.wchart L (fun _ : K' => 𝟙 X) j ≤
      LB.wchart L (fun _ : K => 𝟙 X) (fun _ => j default) := fun j x hx =>
    (mem_wchart_oneTerm default).2 ((mem_wchart_oneTerm (j := j) default).1 hx)
  let s' : (LB.LinComb L (fun _ : K' => 𝟙 X) (fun _ => e)).Sec :=
    secOfGerm (M := LB.LinComb L (fun _ : K' => 𝟙 X) (fun _ => e)) (fun j => resG X (le j) (s.f fun _ => j default))
      fun y j j' hj hj' => by
        refine (gs_res (𝟙 X) y (le j) hj _).trans ((sec_trans s (𝟙 X) y (le j hj) (le j' hj')).trans
          (congrArg₂ (· * ·) (congrArg Units.val ?_) (gs_res (𝟙 X) y (le j') hj' _).symm))
        refine Eq.trans ?_ (gm_linComb L (fun _ : K' => 𝟙 X) (fun _ => e) (𝟙 X) y j j' hj hj').symm
        rw [trF, Fintype.prod_unique, Fintype.prod_unique]
  have hs : ∀ (x : X) (j : K' → L.ι), x ∈ LB.wchart L (fun _ : K' => 𝟙 X) j →
      gs (𝟙 X) x _ (s'.f j) = gs (𝟙 X) x _ (s.f fun _ => j default) := fun x j hx => gs_res (𝟙 X) x (le j) hx _
  refine ⟨s', nonzeroLocus_eq_of _ _ (fun y hy => ?_) fun y j hj => ?_,
    fun x i hx => hs x _ ((mem_wchart_oneTerm default).2 hx)⟩
  · obtain ⟨j, hj⟩ := exists_chart_of_mem_nonzeroLocus hy
    exact ⟨fun _ => j default, (mem_wchart_oneTerm default).2 ((mem_wchart_oneTerm (j := j) default).1 hj)⟩
  · rw [hs y j hj]
    exact (mem_nonzeroLocus_iff_isUnit s (le j hj)).symm
end GlobalTheory
