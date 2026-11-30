-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.chordCoeffCubic_inversionDenom_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:42:52.362894+00:00
-- url     : https://prove2.me/submissions/0f32a3e3-c53b-4ab2-a7a8-c0fb592ac34e

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {CE1 CE2 Cc H : ℝ} (hCc : 0 ≤ Cc) (h1 : 1 ≤ CE1) (h2 : 1 ≤ CE2) (hH : 1 ≤ H) :
    1000 ≤ T2 CE1 CE2 Cc H ∧ 4 * CE1 + CE2 + 1 ≤ T2 CE1 CE2 Cc H ∧ 2 * Cc * H ≤ T2 CE1 CE2 Cc H ∧
      H ≤ T2 CE1 CE2 Cc H := by
  unfold T2
  have hP : 3 ≤ CE1 + CE2 + 1 := by linarith
  have hM1 : 1 ≤ (Cc + 1) * H := by nlinarith
  have hMH : H ≤ (Cc + 1) * H := by nlinarith
  have hMC : Cc * H ≤ (Cc + 1) * H := by nlinarith
  have hCH : 0 ≤ Cc * H := mul_nonneg hCc (by linarith)
  have ha : (CE1 + CE2 + 1) * 1 ≤ (CE1 + CE2 + 1) * ((Cc + 1) * H) :=
    mul_le_mul_of_nonneg_left hM1 (by linarith)
  have hb : 3 * ((Cc + 1) * H) ≤ (CE1 + CE2 + 1) * ((Cc + 1) * H) :=
    mul_le_mul_of_nonneg_right hP (by linarith)
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
end Formalism.MainNotions.ColumnSystems.Pf
