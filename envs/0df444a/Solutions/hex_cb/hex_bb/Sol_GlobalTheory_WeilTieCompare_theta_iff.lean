-- Prove2me | solution 1 for GlobalTheory.WeilTieCompare.theta_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:59:00.890894+00:00
-- url     : https://prove2.me/submissions/e7b63a70-b15b-4695-8d23-f355612ca8f3

import Mathlib
import Definitions.hex_05.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSplitIdemIff
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_a9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsAddHaarMeasureIsAddFundamentalDomainPrei
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_c9.hex_a8.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsJunkLiftNotVanishing
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_28.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealChartInfiniteAdelesCmType
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaContinuous
import Theorems.hex_5e.hex_d9.Thm_GlobalTheory_WeilTieCompare_IsChange_map_zero_iff
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_WeilTieCompare_smooth_iff
import Theorems.hex_61.hex_ab.Thm_GlobalTheory_DualPairCheck_sympl_skew
import Theorems.hex_45.hex_5e.Thm_GlobalTheory_DualPairCompare_exists_infFam
import Theorems.hex_9a.hex_cb.Thm_GlobalTheory_DualPairCompare_plF_bijective
import Theorems.hex_0e.hex_bd.Thm_GlobalTheory_FockCompare_RealChart_exists_chart
import Theorems.hex_75.hex_d7.Thm_GlobalTheory_FockCompare_ThetaCont_continuous_of_level_of_smooth
import Theorems.hex_82.hex_57.Thm_GlobalTheory_FockCompare_exists_real_chart
import Theorems.hex_6f.hex_c1.Thm_GlobalTheory_FockCompare_smooth_iff_sm_and_real_lines
import Theorems.hex_aa.hex_7a.Thm_GlobalTheory_WeilTieCompare_heis_change


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.WeilTieCompare
theorem _root_.solution {A B V W : HSp D} {κ : WA A B ≃+ WA V W} {σ} (hκ : IsChange κ σ) {ψ : AddChar (AF D.host.F) ℂ}
    (hψ : Continuous ψ) (f : WA V W → ℂ) : IsThetaFun ψ V W f ↔ HeisenbergWeilMatrices.IsTheta ψ (f ∘ κ) := by
  have sk : ∀ x y, -symplH V W (κ x) (κ y) = HeisenbergWeilMatrices.hsymp y x := fun x y => by
    rw [← hκ.2.2.1]
    unfold symplH
    rw [DualPairCheck.sympl_skew V W (κ x), mul_neg]
  have lv : ∀ u, Heisenberg₂ ψ V W (κ u) f = f ↔ HeisenbergWeilMatrices.rho ψ u (f ∘ κ) = f ∘ κ := fun u => by
    rw [← heis_change hκ]
    exact (κ.surjective.injective_comp_right.eq_iff).symm
  constructor
  · rintro ⟨h1, ⟨U, hU, h2⟩, -, h4⟩
    refine ⟨fun γ hγ w => ?_, (smooth_iff hκ f).1 h4, U.comap κ.toAddMonoidHom, hU.preimage hκ.1, fun u hu h0 =>
      (lv u).1 (h2 _ hu ((hκ.map_zero_iff _ _).2 h0))⟩
    obtain ⟨δ, hδ⟩ := (hκ.2.2.2.1 γ).2 hγ
    have := h1 δ (κ w)
    rw [show ratW V W δ = κ γ from hδ, sk, ← map_add] at this
    exact this
  · rintro ⟨h1, h2, U, hU, h3⟩
    have l : ∃ U : AddSubgroup (WA V W), IsOpen (U : Set (WA V W)) ∧
        ∀ u ∈ U, u.map (infPart D) = 0 → Heisenberg₂ ψ V W u f = f := by
      refine ⟨U.comap κ.symm.toAddMonoidHom, hU.preimage hκ.2.1, fun u hu h0 => ?_⟩
      obtain ⟨u, rfl⟩ := κ.surjective u
      exact (lv u).2 (h3 u (κ.symm_apply_apply u ▸ hu) ((hκ.map_zero_iff _ _).1 h0))
    have s := (smooth_iff hκ f).2 h2
    obtain ⟨θ, hθ⟩ := DualPairCompare.exists_infFam D
    obtain ⟨ρ, r1, r2, r3⟩ := FockCompare.exists_real_chart D θ hθ (DualPairCompare.plF_bijective D)
    obtain ⟨s', hs'⟩ := FockCompare.RealChart.exists_chart D θ hθ ρ r1 r2 r3
    refine ⟨fun δ w => ?_, l, FockCompare.ThetaCont.continuous_of_level_of_smooth D θ s' hs' ψ hψ V W f l
      (((FockCompare.smooth_iff_sm_and_real_lines D θ s' hs' V W).1 f).1 s), s⟩
    obtain ⟨γ, hγ⟩ := κ.surjective (ratW V W δ)
    obtain ⟨w, rfl⟩ := κ.surjective w
    rw [← hγ, sk, ← map_add]
    exact h1 γ ((hκ.2.2.2.1 γ).1 ⟨δ, hγ.symm⟩) w
end GlobalTheory.WeilTieCompare
