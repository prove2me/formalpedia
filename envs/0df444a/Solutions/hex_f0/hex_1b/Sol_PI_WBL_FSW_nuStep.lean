-- Prove2me | solution 1 for PI.WBL.FSW.nuStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:31:12.869125+00:00
-- url     : https://prove2.me/submissions/2312748c-63ed-429c-9df5-e22f04fa3e8a

import Definitions.hex_76.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_FSStatements
import Definitions.hex_c0.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_UnitNorm_UnrealifyRealify
import Definitions.hex_da.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_FSWeil
import Theorems.hex_4b.hex_06.Thm_PI_WBL_FSW_measurable_psiMap
import Theorems.hex_97.hex_05.Thm_PI_WBL_FSW_muS_ne_zero
import Theorems.hex_0b.hex_15.Thm_PI_WBL_FSW_gHyp_sfinite
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_15.hex_0c.Thm_PI_WBL_Eventually_and
import Theorems.hex_85.hex_a0.Thm_PI_WUN_UH_det
import Theorems.hex_76.hex_24.Thm_PI_WUN_UH_inv
import Theorems.hex_fe.hex_61.Thm_PI_WUN_UH_mul
import Theorems.hex_b6.hex_08.Thm_PI_WUN_muN_conc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.WBL PI.WBL.FSW
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
variable {k r : ℕ}
namespace PI.WBL.FSW
theorem _root_.solution : NuStep := by
  intro k r H _ _ _ Wp _ _ _ _ z π μW μN μG ν σ hG
  obtain ⟨hWs, hNs, hνs, hmap⟩ := gHyp_sfinite hG
  obtain ⟨-, hGh, -, -, ⟨hWh, -⟩, ⟨κ, -, -, hκ⟩, hq⟩ := hG
  have hS0 : μW.prod μN ≠ 0 := fun h0 =>
    muS_ne_zero hGh.2.1 hq (by rw [muSof, h0, Measure.map_zero])
  have hGae : ∀ᵐ y ∂μG, Matrix.of y ∈ UH (Hpk k r) := ae_iff.2 hGh.2.2.1
  rw [hmap] at hGae
  have h1 := Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_psiMap.aemeasurable hGae)
  have hWae : ∀ᵐ p ∂(μW.prod μN), Matrix.of p.1 ∈ UH (Hpk k r) ∧ Matrix.of p.2 ∈ UH (Hpk k r) := by
    have a1 : ∀ᵐ y ∂μW, Matrix.of y ∈ UWset k r z := ae_iff.2 hWh.2.2.1
    have a2 : ∀ᵐ y ∂μN, Matrix.of y ∈ Nset k r := by
      rw [hκ]
      exact ae_iff.2 (PI.WUN.muN_conc κ)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a1,
      Measure.quasiMeasurePreserving_snd.ae a2] with p hp1 hp2
    exact ⟨hp1.1, hp2.1⟩
  have : (ae (μW.prod μN)).NeBot := ae_neBot.2 hS0
  filter_upwards [h1] with x hx
  obtain ⟨p, hp, hp'⟩ := (hx.and hWae).exists
  have hpx : sM p * Matrix.of x ∈ UH (Hpk k r) := hp
  have hs : sM p ∈ UH (Hpk k r) := PI.WUN.UH_mul hp'.1 hp'.2
  have h2 := PI.WUN.UH_mul (PI.WUN.UH_inv hs) hpx
  rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (PI.WUN.UH_det hs), Matrix.one_mul] at h2
end PI.WBL.FSW
