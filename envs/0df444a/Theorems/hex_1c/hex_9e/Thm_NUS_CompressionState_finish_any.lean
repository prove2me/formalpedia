-- Prove2me | Theorems.hex_1c.hex_9e.Thm_NUS_CompressionState_finish_any
-- name    : NUS.CompressionState.finish_any
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:27:46.498424+00:00
-- url     : https://prove2.me/theorems/1c9ee139-826e-54ac-8550-ab65f0b2d8ca
-- title:
--   Compression State: finish any
-- statement:
--   Read off an arbitrary final state by retaining both its core and its boundedly
--   many remaining live representatives.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L4009-L4067
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L4009-L4067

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

theorem NUS.CompressionState.finish_any {p n E : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
    {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M)
    (hcard : (((Fintype.card C + Fintype.card V : ℕ) : ℝ)) ≤
      E * (Real.sqrt n + n / Real.log p))
    (hnorm : M + 1 ≤ (n : ℤ) ^ E) :
    ∃ (K : ℕ) (Q : Submodule ℤ (Fin n → ℤ)),
      Q ≤ S.colLat P ∧
      (∀ (v : Fin n → ℤ) (c : ℤ), c ≠ 0 → c • v ∈ Q → v ∈ Q) ∧
      Module.finrank ℤ Q = n - K ∧
      ((K : ℝ) ≤ E * (Real.sqrt n + n / Real.log p)) ∧
      ∃ b : Module.Basis (Fin K) ℤ ((Fin n → ℤ) ⧸ Q),
        ∀ i : Fin n,
          ∑ k, |b.repr (Submodule.Quotient.mk (Pi.single i 1)) k| ≤
            (n : ℤ) ^ E := by sorry
