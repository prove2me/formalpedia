-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.coarse_degrees_large_of_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:11:18.874667+00:00
-- url     : https://prove2.me/submissions/095053b0-8c73-4a3e-93c3-a8618aa4eaa1

import Definitions.hex_7d.hex_e6.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Bracket
import Definitions.hex_35.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairFacts
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
import Definitions.hex_f1.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptBlocksOfSLine
import Definitions.hex_ae.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeOfStd
import Theorems.hex_20.hex_6a.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarse_degree_gt_quotient
import Theorems.hex_ba.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_Q1
import Theorems.hex_58.hex_1c.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_ba
import Theorems.hex_30.hex_56.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_half_ratio_le_segment_base_of_std
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
import Theorems.hex_52.hex_d0.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_levels
import Theorems.hex_34.hex_4d.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_one_le_level_alt
import Theorems.hex_3c.hex_a6.Thm_Formalism_MainNotions_ColumnSystems_Pf_pos_mem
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 Cde CE1 CE2 : ℝ} {X : Loc} [NeZero X.m] (h : Std C0 Cde CE1 CE2 4 X) (j : Fin (numSeg X.TT))
    (rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ)
    (hd : DigitsOK X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry)) (A : ℕ)
    (hA : ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) * (1 - X.N1 * X.La C0 / X.k) ≤ (A : ℝ)) :
    X.k ^ 3 ≤ (A : ℝ) ∧ (∀ i, X.k ^ 3 ≤ (clA C0 CE1 CE2 X j rz ry i : ℝ)) ∧
      (∀ i, X.k ^ 3 ≤ (clC C0 CE1 CE2 X j rz ry i : ℝ)) ∧ X.k ^ 2 ≤ (X.p : ℝ) ∧ 10 ≤ X.k ∧
      1 ≤ X.La C0 ∧ 4 * X.La C0 ≤ X.k := by
  have hk5 := h.k5
  have hk0 : 0 < X.k := by linarith
  have hY := h.Y1
  have hQ1 := h.Q1
  have hN2 := h.N2
  have hN1 := h.one_le_level_alt
  have hLa := h.La1
  have hb := h.bpos
  have hba := h.ba
  have hde := h.de6
  have hLaK := h.LaK

  have hK240 : 240 * (X.N1 : ℝ) * X.La C0 < X.k := by
    have h1 : 40 * (X.N1 : ℝ) * X.La C0 / X.k < 1 / 6 := lt_of_le_of_lt hLaK hde
    rw [div_lt_iff₀ hk0] at h1
    linarith
  have hNLa : 1 ≤ (X.N1 : ℝ) * X.La C0 := one_le_mul_of_one_le_of_one_le hN1 hLa
  have hk10 : 10 ≤ X.k := by nlinarith
  have hLa4 : 4 * X.La C0 ≤ X.k := by nlinarith
  have hkp : X.k ^ 2 ≤ (X.p : ℝ) := by
    have := h.pk
    have hY2 : 1 ≤ X.Y ^ 2 := one_le_pow₀ hY
    nlinarith [sq_nonneg X.k]

  have hb4 : 4 * X.k ^ 3 * X.Q ≤ X.b' := by
    have hHb := h.Hb
    have hNQY : X.Q ≤ X.N * X.Q ^ 4 * X.Y := by
      have q4 : X.Q ≤ X.Q ^ 4 := le_self_pow₀ hQ1 (by norm_num)
      have hN1' : (1 : ℝ) ≤ X.N := by linarith
      have : X.Q ^ 4 ≤ X.N * X.Q ^ 4 * X.Y := by
        have hq : 0 ≤ X.Q ^ 4 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hN1' hq]
      linarith
    have hk3 : 0 ≤ 4 * X.k ^ 3 := by positivity
    calc 4 * X.k ^ 3 * X.Q ≤ 4 * X.k ^ 3 * (X.N * X.Q ^ 4 * X.Y) := mul_le_mul_of_nonneg_left hNQY hk3
      _ = 4 * X.k ^ 3 * X.N * X.Q ^ 4 * X.Y := by ring
      _ ≤ X.b' := hHb
  have hQ0 : 0 < X.Q := by linarith
  have hk3 : X.k ≤ X.k ^ 3 := by nlinarith
  refine ⟨?_, ?_, ?_, hkp, hk10, hLa, hLa4⟩
  ·
    have hA0 := h.half_ratio_le_segment_base_of_std j
    have hfrac : X.N1 * X.La C0 / X.k ≤ 1 / 2 := by
      rw [div_le_iff₀ hk0]; nlinarith
    have hA0pos : 0 ≤ ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) := le_trans (by positivity) hA0
    have h1 : ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) / 2 ≤ (A : ℝ) := by
      have : ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) * (1 / 2) ≤
          ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) * (1 - X.N1 * X.La C0 / X.k) :=
        mul_le_mul_of_nonneg_left (by linarith) hA0pos
      linarith
    have h2 : X.k ^ 3 ≤ (X.a : ℝ) / (2 * X.Q) / 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  · intro i
    have hPpos : 0 < (X.seg C0 CE1 CE2 j).P X.p i := by
      unfold SegData.P; exact pow_pos (by have := h.p5; omega) _
    have hPQ : ((X.seg C0 CE1 CE2 j).P X.p i : ℝ) ≤ X.Q := by
      have hl := h.levels j i
      exact le_trans hl.2.2.2.2 hl.2.2.2.1
    have hgt := coarse_degree_gt_quotient ((X.seg C0 CE1 CE2 j).bTop i) ((X.seg C0 CE1 CE2 j).P X.p i) (rz i)
      (fun c => (hd.1 i c).1) (hd.2.1 i).1 (hd.2.1 i).2 hPpos
    have hmem := (pos_mem X.TT j i).1
    have hbT : X.b' * (1 - be X C0) ≤ (X.bT (segPos X.TT j i) : ℝ) := (h.winB _ hmem).1
    have hbe : be X C0 ≤ 1 / 2 := by have := h.beLe; have := h.be0; have : 0 ≤ 18 * X.N1 * X.La C0 / X.k := by positivity
                                     linarith
    have hb2 : X.b' / 2 ≤ ((X.seg C0 CE1 CE2 j).bTop i : ℝ) := by
      show X.b' / 2 ≤ (X.bT (segPos X.TT j i) : ℝ)
      nlinarith
    have hP0 : (0 : ℝ) < ((X.seg C0 CE1 CE2 j).P X.p i : ℝ) := by exact_mod_cast hPpos
    have h3 : X.b' / 2 / X.Q ≤ ((X.seg C0 CE1 CE2 j).bTop i : ℝ) / ((X.seg C0 CE1 CE2 j).P X.p i : ℝ) := by
      calc X.b' / 2 / X.Q ≤ X.b' / 2 / ((X.seg C0 CE1 CE2 j).P X.p i : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hP0 hPQ
        _ ≤ _ := div_le_div_of_nonneg_right hb2 hP0.le
    have h4 : 2 * X.k ^ 3 ≤ X.b' / 2 / X.Q := by
      rw [div_div, le_div_iff₀ (by positivity)]; nlinarith
    have hkr : ((X.m : ℝ) + 1) = X.k := rfl
    show X.k ^ 3 ≤ (coarseA X.p (X.seg C0 CE1 CE2 j) (digitBlock rz ry) i : ℝ)
    unfold coarseA
    show X.k ^ 3 ≤ ((((X.seg C0 CE1 CE2 j).bTop i - ∑ c, rz i c) / (X.seg C0 CE1 CE2 j).P X.p i : ℕ) : ℝ)
    rw [hkr] at hgt
    linarith
  · intro i
    have hPpos : 0 < (X.seg C0 CE1 CE2 j).P X.p i := by
      unfold SegData.P; exact pow_pos (by have := h.p5; omega) _
    have hPQ : ((X.seg C0 CE1 CE2 j).P X.p i : ℝ) ≤ X.Q := by
      have hl := h.levels j i
      exact le_trans hl.2.2.2.2 hl.2.2.2.1
    have hgt := coarse_degree_gt_quotient (segATop X.TT X.aT j i) ((X.seg C0 CE1 CE2 j).P X.p i) (ry i)
      (fun c => (hd.1 i c).2) (hd.2.2 i).1 (hd.2.2 i).2 hPpos
    have hmem := (pos_mem X.TT j i).1
    have haT : (X.a : ℝ) ≤ (segATop X.TT X.aT j i : ℝ) := (h.winA _ hmem).1
    have hP0 : (0 : ℝ) < ((X.seg C0 CE1 CE2 j).P X.p i : ℝ) := by exact_mod_cast hPpos
    have ha0 : (0 : ℝ) ≤ X.a := by positivity
    have h3 : (X.a : ℝ) / X.Q ≤ (segATop X.TT X.aT j i : ℝ) / ((X.seg C0 CE1 CE2 j).P X.p i : ℝ) := by
      calc (X.a : ℝ) / X.Q ≤ (X.a : ℝ) / ((X.seg C0 CE1 CE2 j).P X.p i : ℝ) :=
            div_le_div_of_nonneg_left ha0 hP0 hPQ
        _ ≤ _ := div_le_div_of_nonneg_right haT hP0.le
    have h4 : 2 * X.k ^ 3 ≤ (X.a : ℝ) / X.Q := by
      rw [le_div_iff₀ hQ0]; nlinarith
    have hkr : ((X.m : ℝ) + 1) = X.k := rfl
    show X.k ^ 3 ≤ (coarseC X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry) i : ℝ)
    unfold coarseC
    show X.k ^ 3 ≤ (((segATop X.TT X.aT j i - ∑ c, ry i c) / (X.seg C0 CE1 CE2 j).P X.p i : ℕ) : ℝ)
    rw [hkr] at hgt
    linarith
end Formalism.MainNotions.ColumnSystems.Pf
