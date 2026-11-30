-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComponentResInt_proof_de0efed9bd09
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:41:55.762518+00:00
-- url     : https://prove2.me/submissions/13d1b7eb-92b7-410d-a110-2ddc70fb661b

import Mathlib
import Definitions.hex_56.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComponentResInt
import Definitions.hex_6d.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComponentResBadNull
import Definitions.hex_2a.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComponentResFibreFinite
import Definitions.hex_f2.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComponentResFibreSum
import Definitions.hex_9e.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_FourierIntegralBound
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_0f.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeA
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_f5.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentResInt
import Theorems.hex_82.hex_79.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_Res_isPotential_pot_9d0d1fc4fb7a
import Theorems.hex_aa.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isSmoothMetric_of_isSmoothHerm_ffcf1c51959d
import Theorems.hex_5a.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isSmoothPot_logH_9659036c08e0
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_8f.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_goodProjExists
import Theorems.hex_4b.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_pushForward_null


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ComponentResInt
theorem _root_.solution (h₁ : ComponentResBadNull.Statement) (h₂ : ComponentResFibreFinite.Statement)
    (h₃ : ComponentResFibreSum.Statement) : ComponentResInt.Statement := by
  intro K _ _ ι _ P e L W hP hL hW hR
  have hex : ∃ Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ), IsGoodProj P Ψ :=
    goodProjExists K ι P e hP
  unfold ptsIntegral GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.zInt
  rw [dif_pos hex, dif_pos hR]
  set Ψ := hex.choose with hΨdef
  have hΨ : IsGoodProj P Ψ := hex.choose_spec
  set R := hR.some with hRdef
  unfold GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.Res.int
  have hpot : ∀ j, ReciprocityTheory.AnForm.M.IsPotential R.atlas
      (R.pot (GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.logH (L j))) := fun j =>
    R.isPotential_pot (GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.isSmoothPot_logH
      (GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.isSmoothMetric_of_isSmoothHerm W (L j) (hL j)))
  have hgood : ∀ x ∉ resBad R Ψ, ∀ j, x ∈ (R.atlas.chart j).source →
      AnalyticAt ℂ (resProj R Ψ ∘ (R.atlas.chart j).symm) (R.atlas.chart j x) ∧
        LinearMap.det (fderiv ℂ (resProj R Ψ ∘ (R.atlas.chart j).symm) (R.atlas.chart j x) :
          (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) ≠ 0 := by
    intro x hx j hj
    by_contra h
    exact hx (Or.inr ⟨j, hj, h⟩)
  rw [pushForward_null R.atlas _ hpot (resProj R Ψ) (resBad R Ψ) (h₁ K ι P e W R Ψ hP hW hΨ) hgood
    (h₂ K ι P e W R Ψ hP hW hΨ) _ (ReciprocityTheory.AnForm.M.mIntegrableCont R.atlas _ hpot _ continuous_const)]
  refine integral_congr_ae ?_
  filter_upwards [h₃ K ι P e L W R Ψ hP hL hW hΨ] with y hy
  rw [hy]
  exact finsum_mem_congr rfl fun x _ => (one_mul _).symm
end ComponentResInt
end GroundTheory.Heights₂.Heights.HilbertSamuel
