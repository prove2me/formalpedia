-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Push.locDens_div_jacN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:32:19.776135+00:00
-- url     : https://prove2.me/submissions/73df97f9-4ccf-443b-9550-f06c30a2b22f

import Mathlib
import Definitions.hex_aa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsBddConv
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_a6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailMass
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_eb.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreSumAeSheet
import Definitions.hex_c8.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreFinite
import Definitions.hex_6e.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LintegralFibSum
import Definitions.hex_be.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeI
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
import Definitions.hex_8e.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensDivJacN
import Theorems.hex_bd.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_locDens_chart_of_contDiffAt
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_41.hex_70.Thm_ReciprocityTheory_AnForm_A_det_jacC
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Push
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.Push
theorem _root_.solution (A : FinHolAtlas e X) (Φ : Fin e → LocPot X) (q : X → Fin e → ℂ) (S : Set X)
    (hq : ∀ x ∉ S, ∀ j, x ∈ (A.chart j).source →
      AnalyticAt ℂ (q ∘ (A.chart j).symm) (A.chart j x) ∧
        LinearMap.det (fderiv ℂ (q ∘ (A.chart j).symm) (A.chart j x) :
          (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) ≠ 0)
    (hsm : ∀ x ∉ S, ∀ i k, x ∈ (A.chart k).source →
      ContDiffAt ℝ 2 ((Φ i).φ x ∘ (A.chart k).symm) (A.chart k x))
    (j : Fin A.n) {x : X} (hx : x ∈ (A.chart j).source) (hxS : x ∉ S) :
    locDens A Φ j (A.chart j x) / jacN (q ∘ (A.chart j).symm) (A.chart j x) = pushDens A Φ q x := by
  set c := chartIdx A x
  have hc : x ∈ (A.chart c).source := Classical.choose_spec (A.cover x)
  set u := A.chart j x
  have hsu : (A.chart j).symm u = x := (A.chart j).left_inv hx
  set T := A.chart c ∘ (A.chart j).symm with hTdef
  have hT : AnalyticAt ℂ T u :=
    A.holo j c u ⟨(A.chart j).map_source hx, by rw [Set.mem_preimage, hsu]; exact hc⟩
  have hTu : T u = A.chart c x := by simp only [hTdef, Function.comp_apply, hsu]
  have hQc := (hq x hxS c hc).1
  have hQj := (hq x hxS j hx).2
  have heq : q ∘ (A.chart j).symm =ᶠ[𝓝 u] (q ∘ (A.chart c).symm) ∘ T := by
    filter_upwards [((A.chart j).isOpen_inter_preimage_symm (A.chart c).open_source).mem_nhds
      (⟨(A.chart j).map_source hx, by rw [Set.mem_preimage, hsu]; exact hc⟩ :
        u ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart c).source)] with v hv
    simp only [hTdef, Function.comp_apply, (A.chart c).left_inv hv.2]
  have hder : fderiv ℂ (q ∘ (A.chart j).symm) u =
      (fderiv ℂ (q ∘ (A.chart c).symm) (A.chart c x)).comp (fderiv ℂ T u) := by
    rw [heq.fderiv_eq, fderiv_comp u (by rw [hTu]; exact hQc.differentiableAt) hT.differentiableAt,
      hTu]
  have hdet : LinearMap.det (fderiv ℂ (q ∘ (A.chart j).symm) u : (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) =
      LinearMap.det (fderiv ℂ (q ∘ (A.chart c).symm) (A.chart c x) :
        (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) *
      LinearMap.det (fderiv ℂ T u : (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) := by
    rw [hder]
    exact LinearMap.det_comp _ _
  have hloc : locDens A Φ j u = locDens A Φ c (A.chart c x) *
      ‖LinearMap.det (fderiv ℂ T u : (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ))‖ ^ 2 := by
    have := GlobalTheory.CompanionTheory.Ar.Giv.MeasOff.locDens_chart_of_contDiffAt A Φ j c
      ((A.chart j).map_source hx) (by rw [hsu]; exact hc)
      (fun i => by rw [hsu]; exact hsm x hxS i c hc)
    rw [hsu, ReciprocityTheory.AnForm.A.det_jacC, Complex.normSq_eq_norm_sq] at this
    exact this
  have hne := hQj
  rw [hdet] at hne
  have hc1 : ‖LinearMap.det (fderiv ℂ (q ∘ (A.chart c).symm) (A.chart c x) :
      (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ))‖ ≠ 0 := norm_ne_zero_iff.mpr (left_ne_zero_of_mul hne)
  have hc2 : ‖LinearMap.det (fderiv ℂ T u : (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (right_ne_zero_of_mul hne)
  unfold jacN pushDens
  rw [hloc, hdet, norm_mul, mul_pow, show chartIdx A x = c from rfl]
  field_simp
end GlobalTheory.CompanionTheory.Ar.Giv.Push
