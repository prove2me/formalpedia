-- Prove2me | solution 1 for GeneralPieces.ThmHalfPieces.Rcol_le_Delta
-- status  : ACCEPTED   (prove)
-- author  : @nonlocally
-- created : 2026-11-04T23:26:10.152794+00:00
-- url     : https://prove2.me/submissions/45d2b79c-3414-4457-94b8-be8bafd64098

import Definitions.hex_82.hex_0a.Def_GeneralPieces_Ring_Bits
import Definitions.hex_f6.hex_b4.Def_ClauseBound_Boson_Final
import Definitions.hex_5c.hex_51.Def_GeneralPieces_Ring_ThmHalfPieces
import Theorems.hex_52.hex_64.Thm_ClauseBound_Boson_Half_sum_pz_le
set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.ThmHalfPieces
open AppHalfPieces Finset GeneralPieces.Ring GeneralPieces.Sizes GeneralPieces.Lex
variable {lam h : ℕ} {mu : Pieces.Bits lam → Ptn}

theorem solution {s : ℤ} (hs : |s| ≤ 2 * (h : ℤ)) : Rcol h s ≤ Delta h := by
  exact ClauseBound.Boson.Half.sum_pz_le (fun i => 2 * h - s - i)
    (fun i j hij => by omega) (fun i _ => by have := abs_le.1 hs; omega)
