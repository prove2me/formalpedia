-- Prove2me | solution 1 for PanopticFamilia.sube_o_baja_segun_se_cuente
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:11:40.701802+00:00
-- url     : https://prove2.me/submissions/e923a80e-5160-47f3-bad6-7b32b1864717

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_3e.hex_d8.Def_PanopticFamilia
import Theorems.hex_49.hex_19.Thm_PanopticFamilia_dup_iff
import Theorems.hex_d2.hex_55.Thm_PanopticFamilia_fp_baja

set_option autoImplicit true
open PanopticFamilia
namespace PanopticFamilia
theorem _root_.solution (a b s v : ℝ) (n fp fn : ℕ)
    (ha : 0 < a) (hs : 0 < s) (hd : 0 < den a b n fp fn)
    (hv : m a b s n fp fn < v) :
    m a b s n fp fn < m a b (s + v) (n + 1) fp fn ∧
      m a b s n (fp + 1) fn < m a b s n fp fn :=
  ⟨(dup_iff a b s v n fp fn hd).mpr hv, fp_baja a b s n fp fn ha hs hd⟩
end PanopticFamilia
