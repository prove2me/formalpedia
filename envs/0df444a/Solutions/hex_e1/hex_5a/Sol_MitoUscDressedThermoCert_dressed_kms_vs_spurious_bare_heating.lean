-- Prove2me | solution 1 for MitoUscDressedThermoCert.dressed_kms_vs_spurious_bare_heating
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:38:08.817888+00:00
-- url     : https://prove2.me/submissions/15702204-6173-413c-9d1e-e70446809841

theorem solution (g_down g_up : Int)
    (hgd : 0 < g_down) (hKMS : 59000 * g_up <= g_down) :
    610 * (6177 * g_up) < 64 * g_down /\
    470 * 6873 < 16 * 204000 /\
    500 * 5655 < 121 * 23400 := by
  have h1 : (610 * 6177 : Int) < (64 * 59000 : Int) := by decide
  have h3 : 64 * (59000 * g_up) <= 64 * g_down := Int.mul_le_mul_of_nonneg_left hKMS (by omega)
  have hStrict : (610 * 6177 : Int) * g_up < 64 * g_down := by
    by_cases hgu : 0 < g_up
    · have hm := Int.mul_lt_mul_of_pos_right h1 hgu
      have ha : (64 * 59000 : Int) * g_up = 64 * (59000 * g_up) := Int.mul_assoc 64 59000 g_up
      omega
    · have hnonpos : (610 * 6177 : Int) * g_up <= 0 := by
        have hm := Int.mul_nonneg (show (0 : Int) <= 610 * 6177 by decide) (show 0 <= -g_up by omega)
        rw [Int.mul_neg] at hm
        omega
      omega
  have hAssoc : 610 * (6177 * g_up) = (610 * 6177 : Int) * g_up := (Int.mul_assoc 610 6177 g_up).symm
  exact ⟨by omega, by decide, by decide⟩
