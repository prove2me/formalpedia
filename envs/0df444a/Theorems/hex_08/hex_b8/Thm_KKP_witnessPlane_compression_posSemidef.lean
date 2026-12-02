-- Prove2me | Theorems.hex_08.hex_b8.Thm_KKP_witnessPlane_compression_posSemidef
-- name    : KKP.witnessPlane_compression_posSemidef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:59:26.15204+00:00
-- url     : https://prove2.me/theorems/08b8189d-75d4-5cd3-a242-50941c067cd2
-- title:
--   KKP: witness Plane compression pos Semidef
-- statement:
--   Positivity of the actual two-vector compression.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean#L133-L142
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean#L133-L142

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

theorem KKP.witnessPlane_compression_posSemidef (s : ℕ) (hs : 3 ≤ s) :
    ((witnessPlane s)ᵀ * (bridgeGraph s).adjMatrix ℝ * witnessPlane s).PosSemidef := by sorry
