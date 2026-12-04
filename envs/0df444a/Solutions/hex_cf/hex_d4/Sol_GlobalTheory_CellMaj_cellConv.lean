-- Prove2me | solution 1 for GlobalTheory.CellMaj.cellConv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:51:49.390263+00:00
-- url     : https://prove2.me/submissions/b28cee56-997e-4586-95b7-3c1ac0dc9c55

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CellDataExists
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellDataSupport
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRep
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentHaarMeasureRatioStatement
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricMeasureL2NormEqResolutionL2
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellConv
import Theorems.hex_29.hex_77.Thm_GlobalTheory_CellMaj_intN_zero
import Theorems.hex_d5.hex_ea.Thm_GlobalTheory_CellMaj_core
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_a9.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_core
import Theorems.hex_77.hex_c8.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_core
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ef.hex_91.Thm_Formalism_FourierDecayAlt_P_ScalarCastIdentities_core
import Theorems.hex_2f.hex_20.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_intN
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_ef.hex_b5.Thm_Formalism_FourierDecayAlt_P_nilpotent_measure_is_haar
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CellMaj
open Formalism.FourierDecayAlt
namespace GlobalTheory.CellMaj
theorem _root_.solution : CellConv := by
  intro k r L h μG γ μR νR ν hκ hok hgap hC hmono
  obtain ⟨hγ, hpos, -, -, hR, hQ, -⟩ := hC
  have hk : 1 ≤ k := hok.1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hdN : ThreeDimData.dN k r = 2 * (r : ℝ) ^ 2 + 2 * r * k + r := by unfold ThreeDimData.dN; ring
  have hAS : ThreeDimData.AS k r = ((2 * r + k : ℕ) : ℝ) * (2 * (r : ℝ) ^ 2 + 2 * r * k + r) := by
    unfold ThreeDimData.AS; rw [hdN]
  have hAS0 : 0 ≤ ThreeDimData.AS k r := by rw [hAS]; positivity
  have hAG : ThreeDimData.AG k r = 4 * ((k : ℝ) + r) * ((r : ℝ) + 1) := rfl
  have hAG0 : 0 ≤ ThreeDimData.AG k r := by rw [hAG]; positivity
  have he : ((5 * (r + 1) ^ 2 : ℕ) : ℝ) = 5 * ((r : ℝ) + 1) ^ 2 := by push_cast; ring
  have hepos : 0 < ((5 * (r + 1) ^ 2 : ℕ) : ℝ) := by rw [he]; positivity
  unfold GapCell at hgap
  have hRA : 0 ≤ ((r : ℝ) + 1) ^ 2 * (ThreeDimData.AS k r + ThreeDimData.AG k r) := by positivity
  have hbe : 2 * (ThreeDimData.AS k r + ThreeDimData.AG k r) ≤
      (ThreeDimData.aOf r h - ThreeDimData.AG k r - 5 / 2) / ((5 * (r + 1) ^ 2 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hepos, he]; nlinarith
  refine ⟨ThreeDimData.aOf r h - ThreeDimData.AG k r - 5 / 2, by nlinarith, by linarith, ?_⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have hAG' : ThreeDimData.AG k 0 = 4 * (k : ℝ) := by rw [hAG]; push_cast; ring
    refine core L hk hκ hγ hpos hmono hR hQ le_rfl
      (fun a ha => intN_zero (P.nilpotent_measure_is_haar k 0) ha) (by linarith) ?_
    push_cast; nlinarith
  · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hAB : B.AB k r = ThreeDimData.AG k r / 2 + 1 := by unfold B.AB; rw [hAG]; ring
    have hA2 : 2 ≤ ThreeDimData.AS k r := by
      rw [hAS]
      have h3 : (3 : ℝ) ≤ ((2 * r + k : ℕ) : ℝ) := by push_cast; linarith
      have h5 : (5 : ℝ) ≤ 2 * (r : ℝ) ^ 2 + 2 * r * k + r := by nlinarith
      nlinarith
    have hGR : 4 * ((r : ℝ) + 1) ^ 2 ≤ ThreeDimData.AG k r := by rw [hAG]; nlinarith
    refine core L hk hκ hγ hpos hmono hR hQ (bN := B.AB k r) (by rw [hAB]; linarith)
      (fun a ha => P.SliceLastLevel.intN k r _ (P.nilpotent_measure_is_haar k r) a ha) (by rw [hAB]; linarith) ?_
    rw [hAB]; nlinarith
end GlobalTheory.CellMaj
