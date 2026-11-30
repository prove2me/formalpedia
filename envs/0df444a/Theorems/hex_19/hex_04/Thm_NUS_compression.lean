-- Prove2me | Theorems.hex_19.hex_04.Thm_NUS_compression
-- name    : NUS.compression
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:27:51.695621+00:00
-- url     : https://prove2.me/theorems/1904a8d9-86d6-5148-92a3-e0a213c07e0c
-- title:
--   NUS: compression
-- statement:
--   **Proposition 4.1 (Compression).**  There is an absolute constant `C` such that for
--   every prime `p ≥ 64` and every inclusion-minimal example with pairing, there exist
--   `K` and a primitive subgroup `Q ≤ Λ` of rank `n − K` with `K ≤ C(√n + n/log p)`, whose
--   quotient `ℤⁿ/Q` is free of rank `K` with a basis in which the image of every coordinate
--   vector `e_i` has `ℓ¹`-norm at most `n^C`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L4178-L4292
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L4178-L4292

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS
attribute [instance] PackedCompressionState.fintypeC PackedCompressionState.decEqC
  PackedCompressionState.fintypeV PackedCompressionState.decEqV

theorem NUS.compression :
    ∃ C : ℕ, 0 < C ∧
      ∀ (p n : ℕ) (_ : Fact p.Prime) (S : MinimalNUS p n) (P : S.Pairing),
        64 ≤ p →
        ∃ (K : ℕ) (Q : Submodule ℤ (Fin n → ℤ)),
          Q ≤ S.colLat P ∧
          (∀ (v : Fin n → ℤ) (c : ℤ), c ≠ 0 → c • v ∈ Q → v ∈ Q) ∧
          Module.finrank ℤ Q = n - K ∧
          ((K : ℝ) ≤ C * (Real.sqrt n + n / Real.log p)) ∧
          ∃ b : Module.Basis (Fin K) ℤ ((Fin n → ℤ) ⧸ Q),
            ∀ i : Fin n,
              ∑ k, |b.repr (Submodule.Quotient.mk (Pi.single i 1)) k| ≤ (n : ℤ) ^ C := by sorry
