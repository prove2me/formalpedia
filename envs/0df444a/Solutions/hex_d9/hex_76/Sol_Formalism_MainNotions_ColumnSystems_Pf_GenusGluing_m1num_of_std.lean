-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.m1num_of_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:48:05.942331+00:00
-- url     : https://prove2.me/submissions/33725a78-762c-4a2d-8a9c-05fe318d2394

import Definitions.hex_d3.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColNumDef
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Definitions.hex_4f.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXNum
import Theorems.hex_a3.hex_05.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_column_first_coefficient_bound
import Theorems.hex_b0.hex_66.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_column_margin_bound
import Theorems.hex_d6.hex_60.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_column_lower_ratio
import Theorems.hex_00.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_column_first_goal
import Theorems.hex_06.hex_d4.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_column_second_goal
import Theorems.hex_a8.hex_4d.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_column_partial_sum_S
import Theorems.hex_3f.hex_e1.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_column_partial_sum_W
import Theorems.hex_0c.hex_f6.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_three_level_le_eps_prime
import Theorems.hex_ba.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_Q1
import Theorems.hex_fa.hex_bd.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_apos
import Theorems.hex_9e.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_be18
import Theorems.hex_1e.hex_c0.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_eps0
import Theorems.hex_a0.hex_c7.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_eps_ge
import Theorems.hex_06.hex_82.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_forty_epsilon_le_delta
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
import Theorems.hex_a9.hex_b6.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_kb
import Theorems.hex_52.hex_d0.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_levels
import Theorems.hex_34.hex_4d.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_one_le_level_alt
import Theorems.hex_98.hex_a7.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_p1
import Theorems.hex_e1.hex_cc.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_two_rank_mul_Q_le
import Theorems.hex_82.hex_ac.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarse_bounds
import Theorems.hex_80.hex_ba.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarse_degree_alternative
import Theorems.hex_c3.hex_5e.Thm_Formalism_MainNotions_ColumnSystems_Pf_dist_pos_lt
import Theorems.hex_26.hex_9e.Thm_Formalism_MainNotions_ColumnSystems_Pf_segHyp_of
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
theorem _root_.solution {C0 Cde CE1 CE2 : ℝ} {X : Loc} (St : Std C0 Cde CE1 CE2 1 X) (mm : ℝ)
    (hmm : mm = 0 ∨ mm = 12 * (X.c : ℝ)) (n : ℕ) (_hn1 : 1 ≤ n) (hnc : n ≤ X.c)
    (j : Fin (numSeg X.TT)) (b : SegBlock (segS X.TT j) X.m)
    (hb : BLk C0 Cde CE1 CE2 X (((X.c - n : ℕ) : ℝ) * ka1 X) j b) :
    (∑ l : Fin (segS X.TT j), (if (l : ℕ) < (X.seg C0 CE1 CE2 j).sigma then (b.sg l : ℤ) else 0)) ≤
        ⌊(((X.seg C0 CE1 CE2 j).A0 X.p : ℤ) : ℝ) - (mm + (n : ℝ) * ka1 X)⌋ ∧
    ∀ i : Fin (segS X.TT j), (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma →
      (∑ l : Fin (segS X.TT j), (if (l : ℕ) ≤ (i : ℕ) then (b.w l : ℤ) else 0)) +
        (∑ l : Fin (segS X.TT j), (if (l : ℕ) < (X.seg C0 CE1 CE2 j).sigma then (b.sg l : ℤ) else 0)) ≤
        ⌊(((X.seg C0 CE1 CE2 j).A0 X.p : ℤ) : ℝ) - (mm + (n : ℝ) * ka1 X)⌋ := by
  obtain ⟨hdig, -, hS, -, -⟩ := hb
  have H := segHyp_of St j
  have hk5 := St.k5
  have hk0 : 0 < X.k := by linarith
  have hp0 : (0 : ℝ) < X.p := by linarith [St.p1]
  have hN1r := St.one_le_level_alt
  have hQ1 := St.Q1
  have heps0 := St.eps0
  have h40 := St.forty_epsilon_le_delta
  have hde6 := St.de6
  have heps240 : eps X C0 ≤ 1 / 240 := by linarith
  have hc0 : (0 : ℝ) ≤ (X.c : ℝ) := Nat.cast_nonneg _
  have hQj0 : (0 : ℝ) < ((X.p ^ segG X.TT j : ℕ) : ℝ) := by
    push_cast
    exact pow_pos hp0 _
  have hQjQ : ((X.p ^ segG X.TT j : ℕ) : ℝ) ≤ X.Q := by
    push_cast
    exact H.Q
  have hA0lt : ((X.a : ℝ) - X.E0 C0 CE1 CE2) / ((X.p ^ segG X.TT j : ℕ) : ℝ) - 1 <
      (((X.seg C0 CE1 CE2 j).A0 X.p : ℤ) : ℝ) := Int.sub_one_lt_floor _
  obtain ⟨hA0p, hB⟩ := column_first_coefficient_bound (eps := eps X C0) St.apos hQj0 hQjQ St.N5 hA0lt St.kb St.Hc St.N2 St.Y1 (by linarith) St.eps_ge hk5 hQ1
    St.N1k hN1r hc0
  have hka0 : 0 ≤ ka1 X := by
    unfold ka1
    positivity
  have hmm' : mm ≤ 12 * (X.c : ℝ) := by
    rcases hmm with h | h
    · rw [h]; positivity
    · exact h.le
  have hcast : (((X.c - n : ℕ) : ℕ) : ℝ) = (X.c : ℝ) - (n : ℝ) := Nat.cast_sub hnc
  have hmu := column_margin_bound (c := (X.c : ℝ)) (k := X.k) (Q := X.Q) hmm' (Nat.cast_nonneg n) hN1r hka0 rfl
  have hE0 : 0 ≤ ((X.c : ℝ) - (n : ℝ)) * ka1 X := by
    rw [← hcast]
    positivity
  have hs : ((segS X.TT j : ℕ) : ℝ) ≤ (X.N1 : ℝ) := by exact_mod_cast (St.segB j).2
  have hLa0 : 0 ≤ X.La C0 := by linarith [St.La1]
  generalize hA0def : (((X.seg C0 CE1 CE2 j).A0 X.p : ℤ) : ℝ) = A0 at *
  have hBd0 : 0 ≤ 2 * X.La C0 * A0 / X.k + ((X.c : ℝ) - (n : ℝ)) * ka1 X := by
    have : 0 ≤ 2 * X.La C0 * A0 / X.k := by positivity
    linarith
  have hsumS : (∑ l : Fin (segS X.TT j), (if (l : ℕ) < (X.seg C0 CE1 CE2 j).sigma then (b.sg l : ℝ) else 0)) ≤
      2 * (eps X C0 * A0) + (X.N1 : ℝ) * (((X.c : ℝ) - (n : ℝ)) * ka1 X) := by
    have h1 := column_partial_sum_S (X.seg C0 CE1 CE2 j).sigma (fun l => (b.sg l : ℝ)) hBd0 hs
      (fun l hl => by
        have := (hS l hl).2.2.2
        rw [hcast] at this
        exact this)
    have e : (X.N1 : ℝ) * (2 * X.La C0 * A0 / X.k + ((X.c : ℝ) - (n : ℝ)) * ka1 X) =
        2 * (eps X C0 * A0) + (X.N1 : ℝ) * (((X.c : ℝ) - (n : ℝ)) * ka1 X) := by
      unfold eps
      ring
    rw [e] at h1
    exact h1
  constructor
  · rw [Int.le_floor]
    push_cast
    have := column_first_goal hsumS hmu hB heps240 hA0p.le
    linarith
  · intro i hi
    rw [Int.le_floor]
    push_cast
    obtain ⟨hP0, -, -, hQ, hPQ⟩ := St.levels j i
    have hcbi := coarse_bounds (X.bT (segPos X.TT j i)) (X.p ^ (segG X.TT j - (segDists X.TT j).get i)) (b.rz i)
      (fun c => (hdig.1 i c).1) (hdig.2.1 i).1 (hdig.2.1 i).2
    have hAPi : (X.bT (segPos X.TT j i) : ℝ) - X.k * ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) <
        (coarseA X.p (X.seg C0 CE1 CE2 j) b i : ℝ) * ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) :=
      hcbi.2
    have hbTi : X.b' * (1 - _root_.Formalism.MainNotions.ColumnSystems.Pf.be X C0) ≤ (X.bT (segPos X.TT j i) : ℝ) := (H.bT i).1
    have hbe12 : _root_.Formalism.MainNotions.ColumnSystems.Pf.be X C0 ≤ 1 / 12 := by linarith [St.be18]
    have hdich : (coarseA X.p (X.seg C0 CE1 CE2 j) b i : ℝ) * (1 + X.de C0 Cde) < A0 := by
      rw [← hA0def]
      exact (coarse_degree_alternative le_rfl St j b hdig i).1 hi
    have hAi0 : (0 : ℝ) ≤ (coarseA X.p (X.seg C0 CE1 CE2 j) b i : ℝ) := Nat.cast_nonneg _
    have hlow : ∀ l : Fin (segS X.TT j), (l : ℕ) < (i : ℕ) →
        (b.w l : ℝ) ≤ 3 * (coarseA X.p (X.seg C0 CE1 CE2 j) b i : ℝ) / X.p := by
      intro l hl
      have hcbl := coarse_bounds (X.bT (segPos X.TT j l)) (X.p ^ (segG X.TT j - (segDists X.TT j).get l)) (b.rz l)
        (fun c => (hdig.1 l c).1) (hdig.2.1 l).1 (hdig.2.1 l).2
      have hAPl : (coarseA X.p (X.seg C0 CE1 CE2 j) b l : ℝ) *
          ((X.p ^ (segG X.TT j - (segDists X.TT j).get l) : ℕ) : ℝ) ≤ (X.bT (segPos X.TT j l) : ℝ) := hcbl.1
      have hbTl : (X.bT (segPos X.TT j l) : ℝ) ≤ X.b' * (1 + _root_.Formalism.MainNotions.ColumnSystems.Pf.be X C0) := (H.bT l).2
      have hd1 : (segDists X.TT j).get l < (segDists X.TT j).get i := H.dmono (Fin.lt_def.mpr hl)
      have hd2 : (segDists X.TT j).get i < segG X.TT j := (dist_pos_lt X.TT j i).2
      have hPP : (X.p : ℝ) * ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) ≤
          ((X.p ^ (segG X.TT j - (segDists X.TT j).get l) : ℕ) : ℝ) := by
        have hn : X.p * X.p ^ (segG X.TT j - (segDists X.TT j).get i) ≤
            X.p ^ (segG X.TT j - (segDists X.TT j).get l) := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by have := St.p5; omega) (by omega)
        exact_mod_cast hn
      have h3 := column_lower_ratio St.bpos hP0 hk0.le (Nat.cast_nonneg _) hAPl hbTl hPP hAPi hbTi hbe12 (hPQ.trans hQ)
        (St.two_rank_mul_Q_le le_rfl)
      have hw : (b.w l : ℝ) ≤ (coarseA X.p (X.seg C0 CE1 CE2 j) b l : ℝ) := by
        exact_mod_cast (hS l (lt_trans hl hi)).2.1
      rw [le_div_iff₀ hp0]
      have := mul_le_mul_of_nonneg_right hw hp0.le
      linarith
    have hwi : (b.w i : ℝ) ≤ (coarseA X.p (X.seg C0 CE1 CE2 j) b i : ℝ) := by
      exact_mod_cast (hS i hi).2.1
    have hsumW := column_partial_sum_W i (fun l => (b.w l : ℝ)) (by positivity) hs hwi hlow
    have hN1p := three_level_le_eps_prime St
    have hT : 3 * (coarseA X.p (X.seg C0 CE1 CE2 j) b i : ℝ) / X.p * X.p =
        3 * (coarseA X.p (X.seg C0 CE1 CE2 j) b i : ℝ) := div_mul_cancel₀ _ hp0.ne'
    have := column_second_goal hsumW hT hp0 hN1p hAi0 hsumS hmu hB heps0 h40 hde6 hA0p.le hdich
    linarith
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
