-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.segFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:37:12.964612+00:00
-- url     : https://prove2.me/submissions/7fcfb6ab-943e-416c-9ff6-d220798ecc67

import Definitions.hex_3a.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_KappaZeroNonneg
import Definitions.hex_c0.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CoarseCLower
import Theorems.hex_fc.hex_13.Thm_Formalism_MainNotions_G_CountingStatementReduction_hiFacts
import Theorems.hex_30.hex_80.Thm_Formalism_MainNotions_G_CountingStatementReduction_segPos_mem
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f8.hex_59.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_p25


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution {CYb Cde Ck CD Cb Cc : ℝ} (hCYb : 2 ≤ CYb) (hCb : 1 ≤ Cb) (hCD : 0 ≤ CD) (hCE1 : 0 ≤ CE1)
    (hCE2 : 0 ≤ CE2) (hH : flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X) : SegFacts C0 CE1 CE2 X := by
  have hF := hiFacts C0 CYb Cde Ck CD Cb Cc X (by linarith) hH
  obtain ⟨h0, -, hxa0, hxa, -, -, -, -, -, -⟩ := hH
  obtain ⟨hY, hpk, ⟨s0, hs0, -⟩, -, hseg, hN1, hm, hLa8, hb0, hbl, hbh, h12, hbw, hYb, hk2, hlog, hde, hpa, hCk,
    hband, hccl0, hccl1, hDLP, hcs, hbig⟩ := h0
  have hk : X.L.k = (X.L.m : ℝ) + 1 := rfl
  have hp25 := p25 hF
  have hp1 : 1 ≤ X.L.p := by
    have : (1 : ℝ) ≤ (X.L.p : ℝ) := by linarith
    exact_mod_cast this
  have hN : (1 : ℝ) ≤ X.L.N := by
    have : 1 ≤ X.L.TT.card := Finset.card_pos.2 ⟨s0, hs0⟩
    show (1 : ℝ) ≤ (X.L.TT.card : ℝ)
    exact_mod_cast this
  have hQ1 : (1 : ℝ) ≤ X.L.Q := by
    show (1 : ℝ) ≤ (X.L.p : ℝ) ^ X.L.G'
    exact one_le_pow₀ (by linarith)
  have hk1 : (1 : ℝ) ≤ X.L.k := by rw [hk]; have : (0 : ℝ) ≤ X.L.m := Nat.cast_nonneg _; linarith
  have hlogb : 0 ≤ Real.logb X.L.p X.L.a := Real.logb_nonneg (by linarith) hF.a1
  have hDLP0 : 0 ≤ X.L.DLP := by
    refine le_trans ?_ hDLP
    have : (0 : ℝ) ≤ (X.L.N1 : ℝ) ^ 5 + X.L.k ^ 3 := by positivity
    have : 0 ≤ X.L.N := by linarith
    positivity
  have hM : (1 : ℝ) ≤ X.L.cs + X.L.N * X.L.ccl + X.L.n' * X.L.ccl := by
    have h1 : 0 ≤ X.L.N * X.L.ccl := mul_nonneg (by linarith) hccl0
    have h2 : 0 ≤ (X.L.n' : ℝ) * X.L.ccl := mul_nonneg (Nat.cast_nonneg _) hccl0
    linarith
  have hkQ : X.L.k * X.L.Q ≤ X.L.b' := by
    refine le_trans ?_ hbig
    have e1 : X.L.k ≤ X.L.k ^ 3 := le_self_pow₀ hk1 (by norm_num)
    have e2 : X.L.Q ≤ X.L.Q ^ 4 := le_self_pow₀ hQ1 (by norm_num)
    calc X.L.k * X.L.Q = 1 * X.L.k * 1 * X.L.Q * 1 * 1 := by ring
      _ ≤ Cb * X.L.k ^ 3 * X.L.N * X.L.Q ^ 4 * (X.L.cs + X.L.N * X.L.ccl + X.L.n' * X.L.ccl) * X.L.Y := by
          gcongr
  have hPQ : ∀ i, (X.S C0 CE1 CE2).P X.p i ≤ (X.S C0 CE1 CE2).Qj X.p := fun i =>
    Nat.pow_le_pow_right (lt_of_lt_of_le zero_lt_one hp1) (Nat.sub_le _ _)
  have hQj : ((X.S C0 CE1 CE2).Qj X.p : ℝ) ≤ X.L.Q := by
    show ((X.L.p ^ segG X.L.TT X.j : ℕ) : ℝ) ≤ (X.L.p : ℝ) ^ X.L.G'
    push_cast
    exact pow_le_pow_right₀ (by exact_mod_cast hp1) (hseg X.j).1
  have hE0 : 0 ≤ (X.S C0 CE1 CE2).E0 := by
    show 0 ≤ errorTermBound CE1 CE2 X.L.p X.L.k X.L.N1 X.L.Q X.L.c X.L.a X.L.b' (X.L.La C0)
    unfold errorTermBound
    have h1 := hF.La0
    have h2 := hF.b0.le
    have h3 : (0 : ℝ) ≤ X.L.k := by linarith
    have h4 : (0 : ℝ) ≤ X.L.Q := by linarith
    positivity
  refine ⟨hF, fun i => ?_, fun i => Nat.one_le_pow _ _ (lt_of_lt_of_le zero_lt_one hp1), hPQ, ?_, hE0, fun i => ?_, ?_, hY, hxa0, hxa⟩
  · have h1 : ((X.S C0 CE1 CE2).P X.p i : ℝ) ≤ X.L.Q :=
      le_trans (by exact_mod_cast hPQ i) hQj
    have h2 : X.L.k * ((X.S C0 CE1 CE2).P X.p i : ℝ) ≤ X.L.b' :=
      le_trans (mul_le_mul_of_nonneg_left h1 (by linarith)) hkQ
    exact h2
  · have hYb2 : 2 ≤ X.L.Yb := le_trans hCYb hYb
    have : 4 * X.L.La C0 ≤ 2 * X.L.Yb * X.L.N * X.L.La C0 := by
      have h0 := hF.La0
      have hYN : 2 ≤ X.L.Yb * X.L.N := by nlinarith only [hYb2, hN]
      have := mul_le_mul_of_nonneg_right hYN h0
      linarith only [this]
    have h2 : 4 * X.L.La C0 < X.L.k := by linarith
    exact h2
  · exact hF.bT_le _ (segPos_mem X.L.TT X.j i)
  · have h1 := hF.b_lt
    have h2 : ((X.r : ℝ) + 1) ^ 2 ≤ (X.L.p : ℝ) := hF.p_ge
    have hm4 : (4 : ℝ) ≤ (X.L.m : ℝ) := by exact_mod_cast hF.m4
    have hb := hF.b0
    have h4 : 4 * ((X.L.m : ℝ) + 1) ≤ (X.L.p : ℝ) := by nlinarith only [h2, hm4]
    have h5 := mul_le_mul_of_nonneg_right h4 hb.le
    have h3 : ((X.L.m : ℝ) + 1) * X.L.b' ≤ (X.L.a : ℝ) / 4 := by linarith only [h5, h1]
    exact h3
end Formalism.MainNotions.G.SymmetricFormBlocks
