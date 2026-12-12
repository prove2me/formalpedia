-- Prove2me | solution 1 for IsingPottsLadderV4.z2_field_discriminant_and_positivity_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:44:20.90081+00:00
-- url     : https://prove2.me/submissions/c15911ee-5afd-4261-b6ad-20f074798123

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH
import Theorems.hex_b7.hex_00.Thm_IsingPottsLadderV4_sq_nonneg

open IsingPottsLadderV4

theorem solution
    (wn wd un ud : Int) (hwn : 0 < wn) (hwd : 0 < wd) (hun : 0 < un) (hud : 0 < ud) :
    let T : Mat2 := ⟨wn * wn * un * un, wd * wd * un * ud, wd * wd * un * ud, wn * wn * ud * ud⟩
    let disc := (T.m00 - T.m11) * (T.m00 - T.m11) + 4 * T.m01 * T.m10
    0 < disc ∧
    0 < mat2Tr T ∧
    mat2Det T = un * un * ud * ud * (wn * wn * wn * wn - wd * wd * wd * wd) ∧
    (wd < wn → 0 < mat2Det T) ∧
    (wn = wd → mat2Det T = 0) ∧
    (wn < wd → mat2Det T < 0) := by
  intro T disc
  have hsq1 : 0 ≤ (T.m00 - T.m11) * (T.m00 - T.m11) := sq_nonneg _
  have hwn2 : 0 < wn * wn := Int.mul_pos hwn hwn
  have hwd2 : 0 < wd * wd := Int.mul_pos hwd hwd
  have hun2 : 0 < un * un := Int.mul_pos hun hun
  have hud2 : 0 < ud * ud := Int.mul_pos hud hud
  have hu2d2 : 0 < un * un * ud * ud := by
    have h := Int.mul_pos hun2 hud2
    have heq : un * un * ud * ud = (un * un) * (ud * ud) := by grind
    omega
  have hc_pos : 0 < T.m01 := by
    dsimp only [T]
    exact Int.mul_pos (Int.mul_pos hwd2 hun) hud
  have h4c2 : 0 < 4 * T.m01 * T.m10 := by
    have hcc : 0 < T.m01 * T.m01 := Int.mul_pos hc_pos hc_pos
    have heq : 4 * T.m01 * T.m10 = 4 * (T.m01 * T.m01) := by dsimp only [T]; grind
    omega
  have hdisc : 0 < disc := by
    have hd : disc = (T.m00 - T.m11) * (T.m00 - T.m11) + 4 * T.m01 * T.m10 := rfl
    omega
  have htr : 0 < mat2Tr T := by
    dsimp only [mat2Tr, T]
    have h1 : 0 < wn * wn * un * un := Int.mul_pos (Int.mul_pos hwn2 hun) hun
    have h2 : 0 < wn * wn * ud * ud := Int.mul_pos (Int.mul_pos hwn2 hud) hud
    omega
  have hdet_eq : mat2Det T = un * un * ud * ud * (wn * wn * wn * wn - wd * wd * wd * wd) := by
    dsimp only [mat2Det, T]; grind
  refine ⟨hdisc, htr, hdet_eq, ?_, ?_, ?_⟩
  · intro hlt
    rw [hdet_eq]
    have hdiff2 : 0 < wn * wn - wd * wd := by
      have hm := Int.mul_pos (by omega : 0 < wn - wd) (by omega : 0 < wn + wd)
      have heq : wn * wn - wd * wd = (wn - wd) * (wn + wd) := by grind
      omega
    have hdiff4 : 0 < wn * wn * wn * wn - wd * wd * wd * wd := by
      have hm := Int.mul_pos hdiff2 (by omega : 0 < wn * wn + wd * wd)
      have heq : wn * wn * wn * wn - wd * wd * wd * wd = (wn * wn - wd * wd) * (wn * wn + wd * wd) := by grind
      omega
    exact Int.mul_pos hu2d2 hdiff4
  · intro heq
    rw [hdet_eq, heq]; grind
  · intro hlt
    rw [hdet_eq]
    have hdiff2 : 0 < wd * wd - wn * wn := by
      have hm := Int.mul_pos (by omega : 0 < wd - wn) (by omega : 0 < wd + wn)
      have heq : wd * wd - wn * wn = (wd - wn) * (wd + wn) := by grind
      omega
    have hdiff4 : 0 < wd * wd * wd * wd - wn * wn * wn * wn := by
      have hm := Int.mul_pos hdiff2 (by omega : 0 < wd * wd + wn * wn)
      have heq : wd * wd * wd * wd - wn * wn * wn * wn = (wd * wd - wn * wn) * (wd * wd + wn * wn) := by grind
      omega
    have hp := Int.mul_pos hu2d2 hdiff4
    have hneg : un * un * ud * ud * (wn * wn * wn * wn - wd * wd * wd * wd) =
        -(un * un * ud * ud * (wd * wd * wd * wd - wn * wn * wn * wn)) := by grind
    omega
