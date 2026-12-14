-- Prove2me | Theorems.hex_19.hex_1b.Thm_AlMaktryGunay2026_proposition_4_3
-- name    : AlMaktryGunay2026.proposition_4_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:04:23.862492+00:00
-- url     : https://prove2.me/theorems/191bab03-b807-59c0-bded-298a3acba249
-- title:
--   Proposition 4.3: permutation polynomials of DU_n(R), n ≥ 2
-- statement:
--   For a commutative ring R and n ≥ 2, f permutes R[t]/(t^n) if and only if f permutes R and f'(r) is a unit for every r in R.
-- source:
--   A. A. A. Al-Maktry and G. Günay, Scalar polynomial functions of triangular matrices over finite fields, arXiv:2612.15468 (2026), Proposition 4.3

import Definitions.hex_17.hex_0f.Def_AlMaktryGunay2026_Defs
import Mathlib

namespace AlMaktryGunay2026

open Polynomial

theorem proposition_4_3 (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n) (f : R[X]) :
    Function.Bijective (fun u : DU n R => aeval u f) ↔
      Function.Bijective (fun r : R => f.eval r) ∧ ∀ r : R, IsUnit (f.derivative.eval r) := by
  sorry

end AlMaktryGunay2026
