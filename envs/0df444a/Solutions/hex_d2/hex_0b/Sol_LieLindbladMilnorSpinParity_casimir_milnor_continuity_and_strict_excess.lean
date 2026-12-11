-- Prove2me | solution 1 for LieLindbladMilnorSpinParity.casimir_milnor_continuity_and_strict_excess
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:09:16.207919+00:00
-- url     : https://prove2.me/submissions/10d0a4cd-88a1-402b-b7cd-f81f2d568ad2

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem solution (d lam : Int) (hd : 2 ≤ d) (hlam : 1 < lam) :
    (casimirMilnorHom d 1 1 2 = 0) ∧
    (casimirMilnorHom d lam 1 (2 * lam) = 16 * lam * lam * lam * lam * (lam - 1)) ∧
    (0 < casimirMilnorHom d lam 1 (2 * lam)) ∧
    (casimirMilnorHom d lam (2 * lam - 1) (2 * lam) = -16 * (d * d - 2) * lam * lam * lam * lam * lam * (lam - 1)) ∧
    (casimirMilnorHom d lam (2 * lam - 1) (2 * lam) < 0) := by
  have hl2 : 0 < lam * lam := Int.mul_pos (by omega) (by omega)
  have hl4 : 0 < (lam * lam) * (lam * lam) := Int.mul_pos hl2 hl2
  have hl5 : 0 < ((lam * lam) * (lam * lam)) * lam := Int.mul_pos hl4 (by omega)
  have hd2 : 2 ≤ d * d - 2 := by
    have hprod : 0 ≤ (d - 2) * (d + 2) := Int.mul_nonneg (by omega) (by omega)
    have heq : (d - 2) * (d + 2) = d * d - 4 := by grind
    omega
  have h1 : 0 < lam - 1 := by omega
  have hpos1 : 0 < ((lam * lam) * (lam * lam)) * (lam - 1) := Int.mul_pos hl4 h1
  have hpos2 : 0 < (d * d - 2) * ((((lam * lam) * (lam * lam)) * lam) * (lam - 1)) :=
    Int.mul_pos (by omega) (Int.mul_pos hl5 h1)
  refine ⟨by unfold casimirMilnorHom; grind,
          by unfold casimirMilnorHom; grind,
          ?_,
          by unfold casimirMilnorHom; grind,
          ?_⟩
  · have heq : casimirMilnorHom d lam 1 (2 * lam) = 16 * (((lam * lam) * (lam * lam)) * (lam - 1)) := by
      unfold casimirMilnorHom; grind
    omega
  · have heq : casimirMilnorHom d lam (2 * lam - 1) (2 * lam) =
        -16 * ((d * d - 2) * ((((lam * lam) * (lam * lam)) * lam) * (lam - 1))) := by
      unfold casimirMilnorHom; grind
    omega
