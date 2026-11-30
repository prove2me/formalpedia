-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.std_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:01:59.728379+00:00
-- url     : https://prove2.me/submissions/fae6cba0-e073-4b06-a980-8ff05aae063f

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Theorems.hex_64.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_numSeg_le_card
import Theorems.hex_d2.hex_3d.Thm_Formalism_MainNotions_ColumnSystems_Pf_error_ratio_le_epsilon
import Theorems.hex_f7.hex_91.Thm_Formalism_MainNotions_ColumnSystems_Pf_chordCoeffCubic_inversionDenom_inv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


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
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cc H : ℝ} (hCc : 0 ≤ Cc) (hC0 : 1 ≤ C0) (h1 : 1 ≤ CE1) (h2 : 1 ≤ CE2)
    (hH : 1 ≤ H) (t1 : T2 CE1 CE2 Cc H ≤ CYb) (t2 : T2 CE1 CE2 Cc H ≤ Cde) (t3 : T2 CE1 CE2 Cc H ≤ Ck)
    (t4 : T2 CE1 CE2 Cc H ≤ CD) (t5 : T2 CE1 CE2 Cc H ≤ Cb) {X : Loc} (hD : D1num X)
    (hI : HIext C0 CYb Cde Ck CD Cb X) (hc : CBound Cc X) : Std C0 Cde CE1 CE2 H X := by
  have om : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → 1 ≤ x * y := fun x y hx hy => by nlinarith
  obtain ⟨hT1, hT2, hT3, hT4⟩ := chordCoeffCubic_inversionDenom_inv hCc h1 h2 hH
  unfold D1num at hD
  obtain ⟨hpP, hp5, hn2, hnEv⟩ := hD
  unfold HIext WindowHypotheses InWin at hI
  obtain ⟨⟨hY1, hpk, _hEv, hseg, hsegB, hN1, hm, hLaNY, hb, hbl, hbh, _hYbw, _hw2, hCYb, hYbk, hab16,
    hde, hpab, hCk, hband, hccl0, _hccl, hDLP, hcs, hCb⟩, hwA, hwB⟩ := hI
  unfold CBound at hc

  have hkdef : X.k = (X.m : ℝ) + 1 := rfl
  have hmR : 2 * (X.N1 : ℝ) + 2 ≤ X.m := by exact_mod_cast hm
  have hN1R : (1 : ℝ) ≤ X.N1 := by exact_mod_cast hN1
  have sq_level_le_degree : 2 * (X.N1 : ℝ) + 3 ≤ X.k := by rw [hkdef]; linarith
  have hk0 : 0 < X.k := by linarith
  have hkne : X.k ≠ 0 := hk0.ne'
  have hp5R : (5 : ℝ) ≤ X.p := by exact_mod_cast hp5
  have hQdef : X.Q = (X.p : ℝ) ^ X.G' := rfl
  have hQ1 : 1 ≤ X.Q := by rw [hQdef]; exact one_le_pow₀ (by linarith)
  have hQ0 : 0 ≤ X.Q := by linarith
  have hcard : 2 ≤ X.TT.card := le_trans hseg (numSeg_le_card _)
  have hN2 : (2 : ℝ) ≤ X.N := by show (2 : ℝ) ≤ (X.TT.card : ℝ); exact_mod_cast hcard
  have hN0 : (0 : ℝ) ≤ X.N := by linarith
  have hY0 : 0 ≤ X.Y := by linarith
  have hbne : X.b' ≠ 0 := hb.ne'
  have hYb1 : 1 ≤ X.Yb := by linarith
  have hY2 : 1 ≤ X.Y ^ 2 := one_le_pow₀ hY1

  have ha1 : (1 : ℝ) ≤ X.a := by
    have hne : X.a ≠ 0 := by
      intro h
      rw [h, Nat.cast_zero, zero_div] at hpab
      linarith
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have hlogb : 0 ≤ Real.logb X.p X.a := Real.logb_nonneg (by linarith) ha1
  have hDLP0 : 0 ≤ X.DLP := le_trans (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hN0)
    (sq_nonneg _)) (add_nonneg (pow_nonneg (Nat.cast_nonneg _) 5) (pow_nonneg hk0.le 3))) hlogb) hDLP
  have hNc : 0 ≤ X.N * X.ccl := mul_nonneg hN0 hccl0
  have hnc : 0 ≤ (X.n' : ℝ) * X.ccl := mul_nonneg (Nat.cast_nonneg _) hccl0
  have hF8 : 8 ≤ X.cs + X.N * X.ccl + X.n' * X.ccl := by linarith
  have hprod : 1 ≤ Cb * X.k ^ 3 * X.N * X.Q ^ 4 * (X.cs + X.N * X.ccl + X.n' * X.ccl) * X.Y :=
    om _ _ (om _ _ (om _ _ (om _ _ (om _ _ (by linarith) (one_le_pow₀ (by linarith))) (by linarith))
      (one_le_pow₀ hQ1)) (by linarith)) hY1
  have hb1 : 1 ≤ X.b' := le_trans hprod hCb
  have ha5 : (5 : ℝ) ≤ X.a := by
    have h := hpab
    rw [lt_div_iff₀ hb] at h
    have := mul_le_mul hp5R hb1 (by norm_num) (by linarith)
    linarith

  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  have hl4 : Real.log ((2 : ℝ) ^ 2) = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hla : Real.log ((2 : ℝ) ^ 2) ≤ Real.log X.a := Real.log_le_log (by norm_num)
    (by rw [show (2 : ℝ) ^ 2 = 4 by norm_num]; linarith)
  have hloga : 1 ≤ Real.log X.a := by linarith

  have hLadef : X.La C0 = C0 * (X.N1 : ℝ) ^ 2 * Real.log X.a := rfl
  have hLa1 : 1 ≤ X.La C0 := by rw [hLadef]; exact om _ _ (om _ _ hC0 (one_le_pow₀ hN1R)) hloga
  have hLa0 : 0 ≤ X.La C0 := by linarith

  have h16 := hab16
  rw [le_div_iff₀ hb] at h16
  have hm1 : 1 ≤ X.Y * X.Yb * X.N * Real.log X.a := om _ _ (om _ _ (om _ _ hY1 hYb1) (by linarith)) hloga
  have hP1 : 1 ≤ X.Y ^ 2 * X.Yb * X.N * X.La C0 * Real.log X.a :=
    om _ _ (om _ _ (om _ _ (om _ _ hY2 hYb1) (by linarith)) hLa1) hloga
  have hkb : X.k * X.b' ≤ X.a := by
    have := mul_le_mul_of_nonneg_left hP1 (mul_nonneg hk0.le hb.le)
    linarith
  have hYLa : 0 ≤ X.Y * X.La C0 := mul_nonneg hY0 hLa0
  have hK1 : X.Y * X.La C0 * 1 ≤ X.Y * X.La C0 * (X.Y * X.Yb * X.N * Real.log X.a) :=
    mul_le_mul_of_nonneg_left hm1 hYLa
  have hK2 : 2 * (X.Y * X.La C0 * X.b') ≤ X.k * (X.Y * X.La C0 * X.b') :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hYLa hb.le)
  have hK3 : X.k * (X.Y * X.La C0 * 1) * X.b' ≤
      X.k * (X.Y * X.La C0 * (X.Y * X.Yb * X.N * Real.log X.a)) * X.b' :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1 hk0.le) hb.le
  have hKA : 2 * X.Y * X.La C0 * X.b' ≤ X.a := by linarith

  have hLaN : 2 * X.N * X.La C0 ≤ X.k := by
    have := mul_le_mul_of_nonneg_right hYb1 (mul_nonneg hN0 hLa0)
    linarith
  have hv0 : 0 ≤ (X.N1 : ℝ) * X.La C0 / X.k := div_nonneg (mul_nonneg (by linarith) hLa0) hk0.le
  have hr0 : 0 ≤ (X.bh - X.bl) / X.b' := div_nonneg (by linarith) hb.le
  have ed : X.de C0 Cde = Cde * ((X.N1 : ℝ) * X.La C0 / X.k) + 2 * ((X.bh - X.bl) / X.b') := by
    unfold Loc.de; ring
  have hCv : 1000 * ((X.N1 : ℝ) * X.La C0 / X.k) ≤ Cde * ((X.N1 : ℝ) * X.La C0 / X.k) :=
    mul_le_mul_of_nonneg_right (by linarith) hv0
  have e40 : 40 * (X.N1 : ℝ) * X.La C0 / X.k = 40 * ((X.N1 : ℝ) * X.La C0 / X.k) := by ring
  have e18 : 18 * (X.N1 : ℝ) * X.La C0 / X.k = 18 * ((X.N1 : ℝ) * X.La C0 / X.k) := by ring
  have hLaK : 40 * (X.N1 : ℝ) * X.La C0 / X.k ≤ X.de C0 Cde := by linarith
  have eb : be X C0 = (X.bh - X.bl) / X.b' + 2 * (X.La C0 / X.k) := by unfold be; ring
  have hu0 : 0 ≤ X.La C0 / X.k := div_nonneg hLa0 hk0.le
  have hu : X.La C0 / X.k * 1 ≤ X.La C0 / X.k * X.N1 := mul_le_mul_of_nonneg_left hN1R hu0
  have eu : X.La C0 / X.k * X.N1 = (X.N1 : ℝ) * X.La C0 / X.k := by ring
  have hbeLe : be X C0 ≤ X.de C0 Cde / 2 - 18 * X.N1 * X.La C0 / X.k := by linarith
  have hbe0 : 0 ≤ be X C0 := by linarith
  have hkY : 0 < X.k * X.Y := mul_pos hk0 (by linarith)
  have eJ0 : X.J0 C0 = X.La C0 * X.b' / X.k := rfl
  have hJ0 : 0 ≤ X.J0 C0 := by rw [eJ0]; exact div_nonneg (mul_nonneg hLa0 hb.le) hk0.le
  have hJ : 2 * X.J0 C0 ≤ X.a / (X.k * X.Y) := by
    rw [le_div_iff₀ hkY]
    have eJ : 2 * X.J0 C0 * (X.k * X.Y) = 2 * X.Y * X.La C0 * X.b' := by
      rw [eJ0]; field_simp; try ring
    linarith
  have hwinA : ∀ s ∈ X.TT, (X.a : ℝ) ≤ X.aT s ∧ (X.aT s : ℝ) ≤ X.a * (1 + 2 / (X.k * X.Y)) := by
    intro s hs
    obtain ⟨h1s, h2s⟩ := hwA s hs
    refine ⟨h1s, ?_⟩
    have e : (X.a : ℝ) * (1 + 2 / (X.k * X.Y)) = X.a + X.a / (X.k * X.Y) + X.a / (X.k * X.Y) := by ring
    linarith
  have eB1 : X.b' * (1 + be X C0) = X.b' + (X.bh - X.bl) + 2 * X.J0 C0 := by
    rw [eb, eJ0]; field_simp; try ring
  have eB2 : X.b' * (1 - be X C0) = X.b' - (X.bh - X.bl) - 2 * X.J0 C0 := by
    rw [eb, eJ0]; field_simp; try ring
  have hwinB : ∀ s ∈ X.TT, X.b' * (1 - be X C0) ≤ X.bT s ∧ (X.bT s : ℝ) ≤ X.b' * (1 + be X C0) := by
    intro s hs
    obtain ⟨h1s, h2s⟩ := hwB s hs
    constructor <;> linarith
  have hab : X.k * X.Y ^ 2 * X.N * X.La C0 * Real.log X.a ≤ X.a / X.b' := by
    have hq0 : 0 ≤ X.k * X.Y ^ 2 * X.N * X.La C0 * Real.log X.a :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hk0.le (sq_nonneg _)) hN0) hLa0) (by linarith)
    have := mul_le_mul_of_nonneg_left hYb1 hq0
    linarith

  have hk2 : 1 ≤ X.k ^ 2 := by nlinarith
  have hkk3 : X.k * 1 ≤ X.k * X.k ^ 2 := mul_le_mul_of_nonneg_left hk2 hk0.le
  have hz : 0 ≤ X.N * Real.logb X.p X.a := mul_nonneg hN0 hlogb
  have hL1 : X.N * Real.logb X.p X.a * X.k ≤ X.N * Real.logb X.p X.a * (X.k * X.k ^ 2) := by
    have := mul_le_mul_of_nonneg_left hkk3 hz
    linarith
  have hs0 : 0 ≤ (X.N1 : ℝ) ^ 5 + X.k ^ 3 := add_nonneg (pow_nonneg (Nat.cast_nonneg _) 5) (pow_nonneg hk0.le 3)
  have hL2 : X.N * Real.logb X.p X.a * X.k ^ 3 ≤ X.N * Real.logb X.p X.a * ((X.N1 : ℝ) ^ 5 + X.k ^ 3) :=
    mul_le_mul_of_nonneg_left (by have := pow_nonneg (Nat.cast_nonneg X.N1 : (0 : ℝ) ≤ X.N1) 5; linarith) hz
  have hCY : 1 ≤ CD * X.Y ^ 2 := om _ _ (by linarith) hY2
  have hL3 : X.N * Real.logb X.p X.a * ((X.N1 : ℝ) ^ 5 + X.k ^ 3) * 1 ≤
      X.N * Real.logb X.p X.a * ((X.N1 : ℝ) ^ 5 + X.k ^ 3) * (CD * X.Y ^ 2) :=
    mul_le_mul_of_nonneg_left hCY (mul_nonneg hz hs0)
  have hNkL : X.N * X.k * Real.logb X.p X.a ≤ X.DLP := by linarith
  have hF0 : 0 ≤ X.cs + X.N * X.ccl + X.n' * X.ccl := by linarith
  have hcF : (X.c : ℝ) ≤ Cc * (2 * (X.cs + X.N * X.ccl + X.n' * X.ccl)) :=
    le_trans hc (mul_le_mul_of_nonneg_left (by linarith) hCc)
  have hHc' : H * X.c ≤ Cb * (X.cs + X.N * X.ccl + X.n' * X.ccl) := by
    have ha' := mul_le_mul_of_nonneg_left hcF (by linarith : (0 : ℝ) ≤ H)
    have h2CH : 2 * Cc * H ≤ Cb := le_trans hT3 t5
    have hb' := mul_le_mul_of_nonneg_right h2CH hF0
    linarith
  have hG : 0 ≤ X.k ^ 3 * X.N * X.Q ^ 4 * X.Y :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hk0.le 3) hN0) (pow_nonneg hQ0 4)) hY0
  have hHcF : H * X.k ^ 3 * X.N * X.Q ^ 4 * X.c * X.Y ≤ X.b' := by
    have := mul_le_mul_of_nonneg_left hHc' hG
    linarith
  have hHbF : H * X.k ^ 3 * X.N * X.Q ^ 4 * X.Y ≤ X.b' := by
    have hHCb : H ≤ Cb := le_trans hT4 t5
    have hHF : H * 1 ≤ Cb * (X.cs + X.N * X.ccl + X.n' * X.ccl) :=
      mul_le_mul hHCb (by linarith) zero_le_one (by linarith)
    have := mul_le_mul_of_nonneg_left hHF hG
    linarith
  have hCE1 : (0 : ℝ) ≤ CE1 := by linarith
  have hCE2 : (0 : ℝ) ≤ CE2 := by linarith
  have hE0 : 0 ≤ X.E0 C0 CE1 CE2 := by
    unfold Loc.E0 errorTermBound
    refine add_nonneg (mul_nonneg hCE1 (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_)) ?_
    · exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    · exact div_nonneg hb.le (Nat.cast_nonneg _)
    · exact div_nonneg (mul_nonneg (mul_nonneg hLa0 (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) hk0.le)
    · exact div_nonneg (mul_nonneg hLa0 hb.le) hk0.le
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCE2 (sq_nonneg _)) (Nat.cast_nonneg _))
        (sq_nonneg _)) (Nat.cast_nonneg _)

  have hp' : X.k ^ 2 ≤ (X.p : ℝ) := by
    have := mul_le_mul_of_nonneg_left hY2 (sq_nonneg X.k)
    linarith
  have hQ2 : 1 ≤ X.Q ^ 2 := one_le_pow₀ hQ1
  have hHc3 : X.k ^ 3 * X.Q ^ 2 * X.c ≤ X.b' := by
    have hf : 1 ≤ H * X.N * X.Q ^ 2 * X.Y := om _ _ (om _ _ (om _ _ hH (by linarith)) hQ2) hY1
    have hg : 0 ≤ X.k ^ 3 * X.Q ^ 2 * (X.c : ℝ) :=
      mul_nonneg (mul_nonneg (pow_nonneg hk0.le 3) (sq_nonneg _)) (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left hf hg
    linarith
  have hHb3 : X.k ^ 3 * X.Q ≤ X.b' := by
    have hf : 1 ≤ H * X.N * X.Q ^ 3 * X.Y := om _ _ (om _ _ (om _ _ hH (by linarith)) (one_le_pow₀ hQ1)) hY1
    have hg : 0 ≤ X.k ^ 3 * X.Q := mul_nonneg (pow_nonneg hk0.le 3) hQ0
    have := mul_le_mul_of_nonneg_left hf hg
    linarith
  have hk2' : 4 * CE1 + CE2 + 1 ≤ X.k := by
    have hNL : 1 ≤ X.N * X.La C0 ^ 2 := om _ _ (by linarith) (one_le_pow₀ hLa1)
    have := mul_le_mul (le_trans hT2 t3) hNL zero_le_one (by linarith)
    linarith
  have hk1 : (1 : ℝ) ≤ X.k := by linarith
  have hc0 : (0 : ℝ) ≤ (X.c : ℝ) := Nat.cast_nonneg _
  have hN5 := error_ratio_le_epsilon hk1 hp' hN1R hLa1 hQ1 hc0 hb hkb hHc3 hHb3 hCE1 hCE2 hk2'
  exact ⟨hpP, hp5, hn2, hnEv, hY1, hpk, sq_level_le_degree, hN1, hseg, hN2, hsegB, hb, hloga, hLa1, hLaNY, hLaN,
    hLaK, hde, hbeLe, hbe0, hwinA, hwinB, hpab, hab, hband, hHcF, hHbF, hE0, hN5⟩
end Formalism.MainNotions.ColumnSystems.Pf
