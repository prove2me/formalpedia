-- Prove2me | Theorems.hex_10.hex_b3.Thm_KKP_compression_entry
-- name    : KKP.compression_entry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:59:18.50165+00:00
-- url     : https://prove2.me/theorems/10b3ea33-03c8-5e95-9c93-47d482fa2066
-- title:
--   KKP: compression entry
-- statement:
--   The KKP construction uses the compression entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean#L61-L65
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean#L61-L65

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix

theorem KKP.compression_entry {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (Q : Matrix n (Fin 2) ℝ) (i j : Fin 2) :
    (Qᵀ * A * Q) i j = (fun k => Q k i) ⬝ᵥ A *ᵥ (fun k => Q k j) := by sorry
