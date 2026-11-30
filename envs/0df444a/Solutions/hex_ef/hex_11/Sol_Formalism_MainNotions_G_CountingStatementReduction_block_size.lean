-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.block_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:17:09.748515+00:00
-- url     : https://prove2.me/submissions/60e62cfb-baee-4be5-ac5f-f513ca9c3b06

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_30.hex_80.Thm_Formalism_MainNotions_G_CountingStatementReduction_segPos_mem
import Theorems.hex_a4.hex_e5.Thm_Formalism_MainNotions_G_CountingStatementReduction_segNext_mem
import Theorems.hex_44.hex_09.Thm_Formalism_MainNotions_G_CountingStatementReduction_segChain_deg_le
import Theorems.hex_fc.hex_13.Thm_Formalism_MainNotions_G_CountingStatementReduction_hiFacts
import Theorems.hex_55.hex_51.Thm_Formalism_MainNotions_G_CountingStatementReduction_final_num
import Theorems.hex_58.hex_96.Thm_Formalism_MainNotions_G_CountingStatementReduction_degIn_le_sum
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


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
theorem _root_.solution (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) (X : flipOneThree.Inst) (hCYb : 1 ≤ CYb) (hCE1 : 0 ≤ CE1)
    (hCE2 : 0 ≤ CE2) (hH : flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X) (LL : ChainLetters (2 * X.s + 1))
    (hLL : X.BlockLetters C0 CE1 CE2 LL) (S : Set (Fin (2 * X.s + 1))) :
    2 * degIn LL.deg S + X.r ≤ X.p ^ 2 * (8 * X.L.a + X.r) ^ 2 := by
  have hF := hiFacts C0 CYb Cde Ck CD Cb Cc X hCYb hH
  obtain ⟨aTop, haTop, aPlus, -, b, hK, j, jp, -, rfl⟩ := hLL
  have hmR : (4 : ℝ) ≤ (X.L.m : ℝ) := by exact_mod_cast hF.m4
  have hp25 : (25 : ℝ) ≤ (X.L.p : ℝ) := by nlinarith [hF.p_ge]
  have hp1 : 1 ≤ X.p := by
    have : (1 : ℝ) ≤ (X.L.p : ℝ) := by linarith
    exact_mod_cast this
  have ha0 : (0 : ℝ) ≤ (X.L.a : ℝ) := Nat.cast_nonneg _
  have hb10 : 5 / 2 * X.L.b' ≤ (X.L.a : ℝ) / 10 := by nlinarith [hF.b_lt, hF.b0]
  have hE0 : 0 ≤ (X.S C0 CE1 CE2).E0 := by
    show 0 ≤ errorTermBound CE1 CE2 X.L.p X.L.k X.L.N1 X.L.Q X.L.c X.L.a X.L.b' (X.L.La C0)
    unfold errorTermBound
    have h1 := hF.La0
    have h2 := hF.b0.le
    have h3 : (0 : ℝ) ≤ X.L.k := by show (0 : ℝ) ≤ (X.L.m : ℝ) + 1; positivity
    have h4 : (0 : ℝ) ≤ X.L.Q := by show (0 : ℝ) ≤ (X.L.p : ℝ) ^ X.L.G'; positivity
    positivity
  have hLa : (X.S C0 CE1 CE2).La / ((X.r : ℝ) + 1) + 4 / (X.p : ℝ) ^ 2 ≤ 1 := by
    show X.L.La C0 / ((X.L.m : ℝ) + 1) + 4 / (X.L.p : ℝ) ^ 2 ≤ 1
    have h1 : X.L.La C0 / ((X.L.m : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hF.La_lt]
    have h2 : 4 / (X.L.p : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hdeg : ∀ x, (((blockData X.p (X.S C0 CE1 CE2) aTop aPlus X.m b).lettersAt j jp).deg x : ℝ) ≤
      2 * (X.L.a : ℝ) + X.s * ((X.L.a : ℝ) / 10) + 2 * (2 * (X.L.a : ℝ)) * X.s + (X.L.a : ℝ) / 10 := by
    intro x
    have h1 : ((blockData X.p (X.S C0 CE1 CE2) aTop aPlus X.m b).lettersAt j jp).deg x ≤
        (segChain X.p (X.S C0 CE1 CE2) aTop b).deg x :=
      (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    refine le_trans (Nat.cast_le.2 h1) ?_
    refine segChain_deg_le (X.S C0 CE1 CE2) aTop b hK hp1 hE0 hF.La0 hLa (2 * (X.L.a : ℝ)) ((X.L.a : ℝ) / 10)
      (fun i => ?_) ?_ (fun i => ?_) ?_ x
    · exact (hF.bT_le _ (segPos_mem X.L.TT X.j i)).trans hb10
    · exact (hF.bT_le _ (segNext_mem X.L.TT X.j)).trans hb10
    · have h2 := (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 haTop i)).2
      have h3 : (aTop i : ℝ) ≤ (⌊(X.L.a : ℝ) + X.L.a / (X.L.k * X.L.Y) + X.xa⌋₊ : ℝ) := by exact_mod_cast h2
      exact (h3.trans (Nat.floor_le hF.win0)).trans hF.win_le
    · show (X.L.a : ℝ) ≤ 2 * (X.L.a : ℝ)
      linarith
  have hsum : ((degIn ((blockData X.p (X.S C0 CE1 CE2) aTop aPlus X.m b).lettersAt j jp).deg S : ℕ) : ℝ) ≤
      (2 * (X.s : ℝ) + 1) *
        (2 * (X.L.a : ℝ) + X.s * ((X.L.a : ℝ) / 10) + 2 * (2 * (X.L.a : ℝ)) * X.s + (X.L.a : ℝ) / 10) := by
    refine le_trans (Nat.cast_le.2 (degIn_le_sum _ S)) ?_
    push_cast
    refine (Finset.sum_le_sum fun x _ => hdeg x).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact le_rfl
  have hs : 2 * (X.s : ℝ) + 2 ≤ (X.L.m : ℝ) := by exact_mod_cast hF.s_le
  have hfin := final_num (X.L.a : ℝ) (X.L.m : ℝ) (X.s : ℝ) (X.L.p : ℝ) hF.a1 hmR (Nat.cast_nonneg _) hs hF.p_ge
  have : (2 * (degIn ((blockData X.p (X.S C0 CE1 CE2) aTop aPlus X.m b).lettersAt j jp).deg S : ℝ) + (X.L.m : ℝ)) ≤
      (X.L.p : ℝ) ^ 2 * (8 * (X.L.a : ℝ) + (X.L.m : ℝ)) ^ 2 := by linarith
  exact_mod_cast this
end Formalism.MainNotions.G.CountingStatementReduction
