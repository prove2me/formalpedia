-- Prove2me | solution 1 for SLkWildCore.middle_row_rank_drop_k3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:20:24.817161+00:00
-- url     : https://prove2.me/submissions/93fe4b2a-a648-4152-8875-9174d83f0a8f

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT
import Theorems.hex_2a.hex_75.Thm_SLkWildCore_desnanot_jacobi_3x3

open SLkWildCore SLkWildCore.C8Config

theorem solution (a b c d e f g h i : Int)
    (hNW : det2 a b d e = 0) (hNE : det2 b c e f = 0)
    (hSW : det2 d e g h = 0) (hSE : det2 e f h i = 0) :
    det3 a b c d e f g h i = 0 := by
  by_cases he : e = 0
  · subst he
    unfold det2 at hNW hNE hSW hSE
    have hbd : b * d = 0 := by omega
    have hbf : b * f = 0 := by omega
    have hdh : d * h = 0 := by omega
    have hfh : f * h = 0 := by omega
    rcases Int.mul_eq_zero.mp hbd with hb | hd
    · subst hb
      rcases Int.mul_eq_zero.mp hfh with hf | hh
      · subst hf; unfold det3; simp [hdh]
      · subst hh; unfold det3; simp
    · subst hd
      rcases Int.mul_eq_zero.mp hbf with hb | hf
      · subst hb
        rcases Int.mul_eq_zero.mp hfh with hf | hh
        · subst hf; unfold det3; simp
        · subst hh; unfold det3; simp
      · subst hf; unfold det3; simp
  · have hdj := desnanot_jacobi_3x3 a b c d e f g h i
    rw [hNW, hNE, hSW, hSE] at hdj
    have h0 : e * det3 a b c d e f g h i = 0 := by omega
    rcases Int.mul_eq_zero.mp h0 with h | h
    · exact absurd h he
    · exact h
