-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.restFlat_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:18:11.64678+00:00
-- url     : https://prove2.me/submissions/7e39acfd-044d-4ff7-b9c5-5b7a881f9217

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_01.hex_4e.Thm_Formalism_MainNotions_G_CountingStatementReduction_restFlat_proved
import Theorems.hex_b9.hex_2c.Thm_Formalism_MainNotions_G_CountingStatementReduction_Kflat_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution {CYb Cde Ck CD Cb Cc : ℝ} (hCYb : 1 ≤ CYb) (hH : flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X)
    (hs : (X.s : ℝ) ≤ X.L.Y) : RestFlat C0 CE1 CE2 X (Real.exp 3) := by
  have hp : 0 < X.p := X.std.1.prime.pos
  have ha : 1 ≤ X.L.a := by
    obtain ⟨-, -, -, -, -, -, -, -, hb', -, -, -, -, -, -, -, -, hpa, -⟩ := hH.1
    by_contra h
    have hz : X.L.a = 0 := by omega
    rw [hz, Nat.cast_zero, zero_div] at hpa
    have : (0 : ℝ) ≤ (X.L.p : ℝ) := Nat.cast_nonneg _
    linarith
  intro aTop hT aTop' hT'
  have h1 := restFlat_proved (C0 := C0) (CE1 := CE1) (CE2 := CE2) hp ha aTop hT aTop' hT'
  have h2 := Kflat_le hCYb hH hs
  have h3 : 0 ≤ MCl C0 CE1 CE2 X aTop' := by
    unfold MCl
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  exact h1.trans (mul_le_mul_of_nonneg_right h2 h3)
end Formalism.MainNotions.G.CountingStatementReduction
