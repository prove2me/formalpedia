-- Prove2me | Theorems.hex_3a.hex_90.Thm_KKP_bridgeGraph_spectral_gap
-- name    : KKP.bridgeGraph_spectral_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:58:31.133721+00:00
-- url     : https://prove2.me/theorems/3a90fc3f-fbe6-5de0-8f6b-6ea06f117c18
-- title:
--   KKP: bridge Graph spectral gap
-- statement:
--   The exact excess bound from the manuscript, for every integer class size at least three.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean#L157-L168
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/SpectralWitness.lean#L157-L168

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

theorem KKP.bridgeGraph_spectral_gap (s : ℕ) (hs : 3 ≤ s) :
    (656 * (s : ℝ) ^ 2 - 1366 * (s : ℝ) + 62) /
        (3 * (37 * (s : ℝ) - 1) ^ 2) ≤
      BN.F ((bridgeGraph s).isHermitian_adjMatrix ℝ) -
        (4 / 3 : ℝ) * ((bridgeGraph s).edgeFinset.card : ℝ) := by sorry
