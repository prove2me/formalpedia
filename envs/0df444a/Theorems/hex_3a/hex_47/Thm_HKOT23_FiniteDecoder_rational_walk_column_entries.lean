-- Prove2me | Theorems.hex_3a.hex_47.Thm_HKOT23_FiniteDecoder_rational_walk_column_entries
-- name    : HKOT23.FiniteDecoder.rational_walk_column_entries
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T10:17:25.64511+00:00
-- url     : https://prove2.me/theorems/3a47e6cf-ac56-53c2-96c2-c7df0a84ab74
-- title:
--   Exact Gaussian-integer entries of a rational walk
-- statement:
--   Express the entries of a rational walk unitary as the complex Gaussian-integer numerator divided by the common walk denominator.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge

open Classical in
theorem HKOT23.FiniteDecoder.rational_walk_column_entries {d : ℕ} (L : ℕ) (W : Section5IntegerMatrix d)
    (U : Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U.val = ((5:ℂ)^L)⁻¹ • W.toRational.toComplex) :
    ∀ i j, U.val i j = ((W.re i j:ℂ)+(W.im i j:ℂ)*Complex.I)/((5^L:ℕ):ℂ) := by sorry
