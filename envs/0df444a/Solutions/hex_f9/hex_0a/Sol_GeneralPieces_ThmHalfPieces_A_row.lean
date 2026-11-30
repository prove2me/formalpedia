-- Prove2me | solution 1 for GeneralPieces.ThmHalfPieces.A_row
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T23:34:43.47478+00:00
-- url     : https://prove2.me/submissions/8b8c361a-459c-42b6-b0fa-5abd4cee77bd

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_82.hex_0a.Def_GeneralPieces_Ring_Bits
import Definitions.hex_f6.hex_b4.Def_ClauseBound_Boson_Final
import Definitions.hex_5c.hex_51.Def_GeneralPieces_Ring_ThmHalfPieces
import Theorems.hex_e8.hex_50.Thm_GeneralPieces_ThmHalfPieces_piece_row
import Theorems.hex_50.hex_5d.Thm_GeneralPieces_Ring_sum_Pz
import Theorems.hex_a1.hex_73.Thm_P2M_GeneralPieces_Ring_map_toPNat__toN_169eea647133


set_option autoImplicit false
section
section
open GeneralPieces GeneralPieces.ThmHalfPieces
open AppHalfPieces Finset GeneralPieces.Ring GeneralPieces.Sizes GeneralPieces.Lex
variable {lam h : ℕ} {mu : Pieces.Bits lam → Ptn}
namespace GeneralPieces.ThmHalfPieces
theorem _root_.solution (hP : PieceFacts) (hmu : IsMu lam h mu) (hh : 1 ≤ h) (s : ℤ) (x y u v : Pieces.Bits lam) :
    (fam h mu).A s x y u v = ∑ i ∈ range (2 * h + 1), ∑ τ ∈ ClauseBound.Boson.Pz (s + i),
      fa h i (s - h + i) (mu x) (τ.map Nat.toPNat') (mu y) * fb (h - s - i) (mu v) (mu u) (τ.map Nat.toPNat') := by
  change (piece h mu s x y u v).num = _
  rw [piece_row hP hmu hh, Rat.num_intCast]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_Pz]
  exact sum_congr rfl fun σ _ => by rw [map_toPNat'_toN]
end GeneralPieces.ThmHalfPieces
