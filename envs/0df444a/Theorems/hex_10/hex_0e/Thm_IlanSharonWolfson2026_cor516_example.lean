-- Prove2me | Theorems.hex_10.hex_0e.Thm_IlanSharonWolfson2026_cor516_example
-- name    : IlanSharonWolfson2026.cor516_example
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:54:21.066837+00:00
-- url     : https://prove2.me/theorems/100ef226-a314-57cf-a10f-a73fb8eeb4e4
-- title:
--   Corollary 5.1.6 example: $K=4$, $g=1$, weights $\frac12$ on $a=0,2$ hide one copy but not two
-- statement:
--   With $K=4$, $g=1$, angles $2\pi a/4$ and weights $(\frac12,0,\frac12,0)$: the key hides $1$ copy but does not hide $2$ copies ($\hat\mu(1)=0$, $\hat\mu(2)=1$).
-- source:
--   M. Ilan, N. Sharon, I. Wolfson, Perfect Secrecy under Quantum Key Reuse: Copy Thresholds, Onset, and Noise, arXiv:2612.05730v1 (2026), Corollary 5.1.6, example after the statement

import Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
import Mathlib

namespace IlanSharonWolfson2026

theorem cor516_example :
    Hides ![1 / 2, 0, 1 / 2, 0] (fun a : Fin 4 => 2 * Real.pi * a / 4) 1 1 ∧
      ¬ Hides ![1 / 2, 0, 1 / 2, 0] (fun a : Fin 4 => 2 * Real.pi * a / 4) 2 1 := by sorry

end IlanSharonWolfson2026
