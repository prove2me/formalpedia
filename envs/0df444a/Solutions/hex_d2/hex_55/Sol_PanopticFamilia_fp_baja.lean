-- Prove2me | solution 1 for PanopticFamilia.fp_baja
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:06:15.4084+00:00
-- url     : https://prove2.me/submissions/2c0e3ee8-0a63-4c3c-a8ce-c11f3e8cde44

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_3e.hex_d8.Def_PanopticFamilia
import Theorems.hex_c4.hex_07.Thm_PanopticFamilia_m_def
import Theorems.hex_6f.hex_fe.Thm_PanopticFamilia_den_fp

set_option autoImplicit true
open PanopticFamilia
namespace PanopticFamilia
theorem _root_.solution (a b s : ℝ) (n fp fn : ℕ) (ha : 0 < a) (hs : 0 < s)
    (hd : 0 < den a b n fp fn) :
    m a b s n (fp + 1) fn < m a b s n fp fn := by
  have hd2 : (0 : ℝ) < den a b n fp fn + a := by linarith
  rw [m_def, m_def, den_fp, div_lt_div_iff₀ hd2 hd]
  nlinarith
end PanopticFamilia
