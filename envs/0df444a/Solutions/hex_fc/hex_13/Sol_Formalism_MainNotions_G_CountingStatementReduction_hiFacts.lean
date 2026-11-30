-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.hiFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:34:16.029225+00:00
-- url     : https://prove2.me/submissions/a9f3145a-fce5-4470-8cfb-d91148acd924

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial Finset
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (C0 CYb Cde Ck CD Cb Cc : ℝ) (X : flipOneThree.Inst) (hCYb : 1 ≤ CYb)
    (hH : flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X) : HIFacts C0 X := by
  obtain ⟨h0, -, hxa0, hxa, hxb0, hxb, hbT, -, -, -⟩ := hH
  obtain ⟨hY, hpk, ⟨s0, hs0, -⟩, -, hseg, hN1, hm, hLa8, hb0, hbl, hbh, -, hbw, hYb, hk2, -, -, hpa, -⟩ := h0
  have hk : X.L.k = (X.L.m : ℝ) + 1 := rfl
  have hm4 : 4 ≤ X.L.m := by omega
  have hmR : (4 : ℝ) ≤ (X.L.m : ℝ) := by exact_mod_cast hm4
  have hk5 : (5 : ℝ) ≤ X.L.k := by rw [hk]; linarith
  have hN : (1 : ℝ) ≤ X.L.N := by
    have : 1 ≤ X.L.TT.card := Finset.card_pos.2 ⟨s0, hs0⟩
    show (1 : ℝ) ≤ (X.L.TT.card : ℝ)
    exact_mod_cast this
  have hLa0 : 0 ≤ X.L.La C0 := by
    have h1 : (1 : ℝ) ≤ X.L.N * X.L.Y := by nlinarith
    have := Real.log_nonneg h1
    linarith
  have hYb1 : (1 : ℝ) ≤ X.L.Yb := hCYb.trans hYb
  have hLa_lt : X.L.La C0 < X.L.k / 2 := by
    have h1 : (1 : ℝ) ≤ X.L.Yb * X.L.N := by nlinarith
    have h2 : X.L.La C0 ≤ X.L.Yb * X.L.N * X.L.La C0 := le_mul_of_one_le_left hLa0 h1
    linarith
  have hp : X.L.k ^ 2 ≤ (X.L.p : ℝ) := by
    have h1 : (1 : ℝ) ≤ X.L.Y ^ 2 := by nlinarith
    have h2 : X.L.k ^ 2 ≤ X.L.k ^ 2 * X.L.Y ^ 2 := le_mul_of_one_le_right (by positivity) h1
    linarith
  have hp25 : (25 : ℝ) ≤ (X.L.p : ℝ) := by nlinarith
  have hpb : (X.L.p : ℝ) * X.L.b' < X.L.a := by rwa [lt_div_iff₀ hb0] at hpa
  have ha0 : (0 : ℝ) < X.L.a := by
    have : 0 < (X.L.p : ℝ) * X.L.b' := by positivity
    linarith
  have ha1 : (1 : ℝ) ≤ X.L.a := by
    have : 0 < X.L.a := by exact_mod_cast ha0
    exact_mod_cast this
  have hJ0 : X.L.J0 C0 ≤ X.L.b' / 2 := by
    unfold Formalism.MainNotions.ColumnSystems.Loc.J0
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hb25 : 25 * X.L.b' < X.L.a := by nlinarith
  refine ⟨hm4, ?_, by rw [← hk]; exact hp, ha1, hLa0, by rw [← hk]; exact hLa_lt, hb0, hpb, ?_, ?_, ?_⟩
  · have := (hseg X.j).2
    show 2 * segS X.L.TT X.j + 2 ≤ X.L.m
    omega
  · intro s hs
    have := (hbT s hs).2
    linarith
  · have h1 : (X.L.a : ℝ) / (X.L.k * X.L.Y) ≤ X.L.a / 5 := by
      apply div_le_div_of_nonneg_left ha0.le (by norm_num)
      nlinarith
    linarith
  · have h1 : 0 ≤ (X.L.a : ℝ) / (X.L.k * X.L.Y) := by positivity
    linarith
end Formalism.MainNotions.G.CountingStatementReduction
