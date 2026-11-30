-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricTransportSmooth_proof_45b1b42827f1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:00:57.229375+00:00
-- url     : https://prove2.me/submissions/42910f68-6735-445e-8266-97321760b93e

import Mathlib
import Definitions.hex_de.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStA
import Definitions.hex_53.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMetricTransportSmooth
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
import Definitions.hex_e1.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricTransportSmooth
import Theorems.hex_56.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricTransportSmooth_matActC_one_1d53a2f06794
import Theorems.hex_56.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricTransportSmooth_matActC_zero_a2bc2a002176
import Theorems.hex_e3.hex_61.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_contDiff_matActC_b029b2b3b132
import Theorems.hex_67.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_matActC_mul_4b5a37caea78
import Theorems.hex_cb.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_matActC_one_cf3e2a16ed17
import Theorems.hex_a5.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isInvMat_mul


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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ChangeOfLattice
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MetricTransportSmooth
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.MetricTransportSmooth
theorem _root_.solution : MetricTransportSmooth.Statement := by
  intro κ _ B m m' hB hm hm'
  classical
  obtain ⟨B', hBB', hB'B⟩ := isInvMat_mul hB
  have hinv : ∀ w, matActC B (matActC B' w) = w := fun w => by
    rw [matActC_mul, hBB', matActC_one]
  have heq : ∀ w, m'.ρ w = m.ρ (matActC B' w) := fun w => by
    rw [← hm' (matActC B' w), hinv]
  have hmaps : Set.MapsTo (matActC B') {z : Ix κ → ℂ | z ≠ 0} {z | z ≠ 0} := fun w hw h0 => by
    apply hw
    rw [← hinv w, h0, matActC_zero]
  exact (hm.comp (contDiff_matActC B').contDiffOn hmaps).congr fun w _ => heq w
end GroundTheory.Heights₂.Heights.HilbertSamuel.MetricTransportSmooth
