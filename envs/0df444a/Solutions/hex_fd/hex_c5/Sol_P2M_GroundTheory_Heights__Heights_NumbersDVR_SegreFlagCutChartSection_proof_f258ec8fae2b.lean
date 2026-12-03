-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_proof_f258ec8fae2b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:21:32.243806+00:00
-- url     : https://prove2.me/submissions/018c1955-a2d1-4d7b-878a-2ac03b91496d

import Mathlib
import Definitions.hex_90.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutChartSection
import Definitions.hex_60.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionChart
import Definitions.hex_4e.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSection
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_88.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_chartMonoZ_homog_94b18e153b90
import Theorems.hex_b7.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_aeval_flagProjPt_eq_zero_bbb716689723
import Theorems.hex_4b.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_chartMonoZ_dvd_46d101a26bc0
import Theorems.hex_65.hex_72.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_chart_data_f42676b7cedd
import Theorems.hex_82.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_exists_flagCoord_eq_3a3fa063721b
import Theorems.hex_52.hex_01.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_isMultiHomogIdeal_pointIdeal_d9ca5e950d3a
import Theorems.hex_93.hex_77.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_saturate_89a8354672d4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor SegreFlagCutChartSection
noncomputable section
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace SegreFlagCutChartSection
theorem _root_.solution : SegreFlagCutChartSection.Statement := by
  intro O _ _ _ ϖ hϖ Ω _ _ K _ _ ι _ y d hV N E _ _ B B' hB w w' x x' f g hfl M M' a₀ a₀' φ φ' hφ hφ'
    Φ _ _ _ _ e t ht k hk c hc
  classical
  have hsame₀ : ∀ i j : Fin N, i < j → w.repr (w i) j = 0 := fun i j h => by
    rw [Module.Basis.repr_self, Finsupp.single_apply, if_neg (ne_of_lt h)]
  constructor
  · obtain ⟨β, δ, lam, Y, c'', hβ0, hlam, hlamv, hYh, hYs, hYv, hc''⟩ :=
      chart_data (O := O) y B w w e x hfl.flag hsame₀ a₀ φ hφ φ φ' t k hk c hc (some none)
        (fun l => X ⟨some none, l⟩) (fun l => isWeightedHomogeneous_X O _ _)
        (fun l => by rw [aeval_X]; rfl)
    obtain ⟨t', ht'⟩ := exists_flagCoord_eq w e k c'' hc''
    refine ⟨Pi.single (some none) 1 + vdeg (fun j => (β j + (x ⟨k, hk⟩ j - a₀ j)).toNat), vdeg β, lam,
      chartMonoZ O M M' c β, β, rfl, hlam, chartMonoZ_homog c β, ?_, hlamv, ?_⟩
    · funext o
      rcases o with _ | _ | j
      · simp [vdeg, zetaFirst, liftPairDeg]
      · simp [vdeg, zetaFirst, liftPairDeg]
      · have := hβ0 j
        simp [vdeg, zetaFirst, liftPairDeg]
        omega
    · let gg : (Σ o : Option K, bundleIdx (bundleIdx ι M) M' (Function.Embedding.some o)) →
          MRing (bundleIdx (bundleIdx ι M) M') O := fun p =>
        match p with
        | ⟨none, l⟩ => Y l
        | ⟨some kk, i⟩ => X ⟨some (some kk), i⟩
      refine saturate Function.Embedding.some none (flagClosurePt y w e φ φ' t (k + 1)) lam
        (chartMonoZ O M M' c δ) _ _ (chartMonoZ_dvd c δ) (Pi.single (some none) 1 + vdeg δ) gg ?_ ?_ _
        (isMultiHomogIdeal_pointIdeal _) ?_
      · rintro ⟨_ | kk, i⟩ h
        · exact absurd rfl h
        · rfl
      · rintro ⟨_ | kk, l⟩ h
        · exact ⟨hYh l, hYs l⟩
        · exact absurd h (Option.some_ne_none kk)
      · intro q hq
        have hpt : (fun p => aeval (flagClosurePt y w e φ φ' t (k + 1)) (gg p)) =
            flagProjPt Function.Embedding.some y w e φ φ' t' k := by
          funext p
          rcases p with ⟨_ | kk, i⟩
          · show aeval _ (Y i) = _
            rw [hYv i]
            show genVal w c'' (φ i) = projCoord y w φ (flagCoord w e t' k) ⟨none, i⟩
            rw [ht']
            rfl
          · show aeval _ (X _) = _
            rw [aeval_X]
            rfl
        rw [hpt]
        exact aeval_flagProjPt_eq_zero _ y w e φ φ' ht k hq t'
  · obtain ⟨β, δ, lam, Y, c'', hβ0, hlam, hlamv, hYh, hYs, hYv, hc''⟩ :=
      chart_data (O := O) y B' w w' e x' hfl.flag' hfl.sameFlag a₀' φ' hφ' φ φ' t k hk c hc none
        (fun l => X ⟨none, l⟩) (fun l => isWeightedHomogeneous_X O _ _)
        (fun l => by rw [aeval_X]; rfl)
    obtain ⟨t', ht'⟩ := exists_flagCoord_eq w e k c'' hc''
    refine ⟨Pi.single none 1 + vdeg (fun j => (β j + (x' ⟨k, hk⟩ j - a₀' j)).toNat), vdeg β, lam,
      chartMonoZ O M M' c β, β, rfl, hlam, chartMonoZ_homog c β, ?_, hlamv, ?_⟩
    · funext o
      rcases o with _ | _ | j
      · simp [vdeg, zetaSecond, liftPairDeg]
      · simp [vdeg, zetaSecond, liftPairDeg]
      · have := hβ0 j
        simp [vdeg, zetaSecond, liftPairDeg]
        omega
    · let gg : (Σ o : Option K, bundleIdx (bundleIdx ι M) M' (secondFactorBlocks o)) →
          MRing (bundleIdx (bundleIdx ι M) M') O := fun p =>
        match p with
        | ⟨none, l⟩ => Y l
        | ⟨some kk, i⟩ => X ⟨some (some kk), i⟩
      refine saturate secondFactorBlocks none (flagClosurePt y w e φ φ' t (k + 1)) lam
        (chartMonoZ O M M' c δ) _ _ (chartMonoZ_dvd c δ) (Pi.single none 1 + vdeg δ) gg ?_ ?_ _
        (isMultiHomogIdeal_pointIdeal _) ?_
      · rintro ⟨_ | kk, i⟩ h
        · exact absurd rfl h
        · rfl
      · rintro ⟨_ | kk, l⟩ h
        · exact ⟨hYh l, hYs l⟩
        · exact absurd h (Option.some_ne_none kk)
      · intro q hq
        have hpt : (fun p => aeval (flagClosurePt y w e φ φ' t (k + 1)) (gg p)) =
            flagProjPt secondFactorBlocks y w e φ φ' t' k := by
          funext p
          rcases p with ⟨_ | kk, i⟩
          · show aeval _ (Y i) = _
            rw [hYv i]
            show genVal w c'' (φ' i) = ∑ j, flagCoord w e t' k j * algebraMap Ω Φ (φ' i (w j))
            rw [ht']
            rfl
          · show aeval _ (X _) = _
            rw [aeval_X]
            rfl
        rw [hpt]
        exact aeval_flagProjPt_eq_zero _ y w e φ φ' ht k hq t'
end SegreFlagCutChartSection
end GroundTheory.Heights₂.Heights.NumbersDVR
