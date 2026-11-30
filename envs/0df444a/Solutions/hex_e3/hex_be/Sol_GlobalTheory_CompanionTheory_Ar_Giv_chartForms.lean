-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.chartForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:35:20.386569+00:00
-- url     : https://prove2.me/submissions/4cd006bd-4dbf-4ebb-9cab-6ece197fb0c6

import Mathlib
import Definitions.hex_df.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChartParts
import Definitions.hex_48.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcChart
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_9a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalChart
import Theorems.hex_07.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Giv_exists_forms_of_linear
import Theorems.hex_58.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Giv_chartScale_mul_first
import Theorems.hex_94.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_graphSecondForm_single
import Theorems.hex_7a.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_Giv_chartScale_mul_second
import Theorems.hex_a3.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_chartScale_eq_zero
import Theorems.hex_12.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Giv_chartSecond_eq_zero
import Theorems.hex_ae.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Giv_exists_lift
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_0c.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_smul_mem_dual_eca768349be9
import Theorems.hex_9d.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_smul_mem_dual_e584c99b8d43
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
open GroundTheory.Heights₂.Heights.StackedExceptionalChart GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : DualStackedExcChartForms.Statement := by
  intro K _ _ i F F' T _ _ b b' a hi hlt hcov hab k _ ρ π y₀ m g α M hX v u
  obtain ⟨hρ, -, hy₀, hg, -, hM0, hMs, -, -, h10, -, h12⟩ := hX
  have hk : ∀ ω, ρ ω = 0 → chartScale b' a v u ω = 0 := fun ω hω =>
    chartScale_eq_zero b b' hab v u (h10 ω hω _ (b' v).2)
  obtain ⟨σ₀, hσ⟩ := exists_lift ρ hρ (chartScale b' a v u) hk
  refine ⟨σ₀, fun ω c hc => by rw [hσ]; exact chartScale_mul_first b' a v u ω hc, ?_⟩
  let Y : Fin (m + 1) → Fin i → K := Fin.cons y₀ g
  have hY : ∀ j, Y j ∈ F.lattice := by
    refine Fin.cases ?_ fun j => ?_
    · exact hy₀
    · exact hlt.le (hg j)
  have hEval : ∀ (φ : dualLattice F) (j), evalVec ρ Y hY φ j = ρ (evalInt (hY j) φ) := fun _ _ => rfl
  obtain ⟨W, hW⟩ := exists_forms_of_linear σ₀ (evalVec ρ Y hY) (chartSecond b b' a v u)
    (fun c φ => by
      obtain ⟨ω, rfl⟩ := hρ c
      refine ⟨⟨_, smul_mem_dual F ω φ.2⟩, ?_, ?_⟩
      · funext j
        rw [Pi.smul_apply, hEval, hEval, smul_eq_mul, ← map_mul]
        congr 1
        refine (eq_evalInt (hY j) _ ?_).symm
        rw [map_mul, algebraMap_evalInt, smul_dotProduct, smul_eq_mul]
      · rw [hσ]
        exact (chartScale_mul_second b b' hab v u ω rfl).symm)
    (fun φ hφ => by
      have h0 : ∀ j, ρ (evalInt (hY j) φ) = 0 := fun j => congrFun hφ j
      refine chartSecond_eq_zero b b' hab v u (P := fun c => ρ c = 0) hk
        (h12 φ φ.2 (fun c hc => ?_) (fun j c hc => ?_))
      · rw [eq_evalInt (hY 0) φ hc]
        exact h0 0
      · rw [eq_evalInt (hY j.succ) φ hc]
        exact h0 j.succ)
  refine ⟨W, fun t => ?_⟩
  have hE : ∀ j, evalVec ρ Y hY (b t) j = M t j := by
    refine Fin.cases ?_ fun j => ?_
    · obtain ⟨c, hc, hcM⟩ := hM0 t
      rw [hEval, ← eq_evalInt (hY 0) (b t) hc, hcM]
    · obtain ⟨c, hc, hcM⟩ := hMs t j
      rw [hEval, ← eq_evalInt (hY j.succ) (b t) hc, hcM]
  have h1 := hW (b t)
  simp only [hE] at h1
  rw [h1]
  show excChartMap b' a v u (graphSecondForm (b.equivFun (b t))) = _
  have h2 : b.equivFun (b t) = Pi.single t 1 := by
    funext s
    rw [Module.Basis.equivFun_self, Pi.single_apply]
    simp [eq_comm]
  rw [h2, graphSecondForm_single]
end GlobalTheory.CompanionTheory.Ar.Giv
