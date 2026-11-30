-- Prove2me | solution 1 for Formalism.MainNotions.S.formal_degree_two_sided_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:46:43.090206+00:00
-- url     : https://prove2.me/submissions/3f9dd71c-b072-4e1c-b4b0-12bcd870ca72

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Theorems.hex_9e.hex_44.Thm_Formalism_MainNotions_S_gamOf_eq
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7}
variable (L : SizeData₂ D)
variable (P : ParameterChoice' D L)
namespace Formalism.MainNotions.S
theorem _root_.solution (C0 : ℝ) (h1 : 1 ≤ C0)
    (hW : ∀ u, C0⁻¹ ≤ (D.duS u : ℝ) * Formalism.MainNotions.GamOf L ^ 2 / D.what₂.Dstar ∧
      (D.duS u : ℝ) * Formalism.MainNotions.GamOf L ^ 2 / D.what₂.Dstar ≤ C0) (u : D.what₂.Word) :
    (D.mem u).A.GamP ^ (-2 : ℤ) * D.what₂.Dstar / C0 ≤ (D.duS u : ℝ) ∧
      (D.duS u : ℝ) ≤ (D.mem u).A.GamP ^ (-2 : ℤ) * D.what₂.Dstar * C0 := by
  obtain ⟨a, b⟩ := hW u
  rw [gamOf_eq L u] at a b
  have hG : 0 < (D.mem u).A.GamP := lt_trans one_pos (D.mem u).A.one_lt_gammaP
  have hD : 0 < D.what₂.Dstar := by rw [← D.Dstar_eq u]; exact (D.mem u).A.Dstar_pos
  have hC : 0 < C0 := by linarith
  have hG2 : 0 < (D.mem u).A.GamP ^ 2 := by positivity
  have e : (D.mem u).A.GamP ^ (-2 : ℤ) = ((D.mem u).A.GamP ^ 2)⁻¹ := by
    rw [zpow_neg]; norm_cast
  rw [e]
  rw [le_div_iff₀ hD] at a
  rw [div_le_iff₀ hD] at b
  constructor
  · rw [div_le_iff₀ hC, inv_mul_le_iff₀ hG2]
    have : C0⁻¹ * D.what₂.Dstar * C0 = D.what₂.Dstar := by field_simp
    nlinarith
  · rw [mul_assoc, le_inv_mul_iff₀ hG2]
    linarith
end Formalism.MainNotions.S
