-- Prove2me | Theorems.hex_0f.hex_34.Thm_HKOT23_FiniteSampler_embed_rational_local_gate
-- name    : HKOT23.FiniteSampler.embed_rational_local_gate
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:54:02.214172+00:00
-- url     : https://prove2.me/theorems/0f344b59-c795-56ce-9328-daf0c340f1a1
-- title:
--   Preserve denominator and entry bounds when embedding a gate
-- statement:
--   Embedding a Gaussian-rational local gate extends its numerator by zero and identity factors without increasing entry bounds.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge

set_option autoImplicit false
set_option linter.all false

open QAlgorithms Matrix

theorem HKOT23.FiniteSampler.embed_rational_local_gate {q b : ℕ} (e : Fin q ↪ Fin b)
    (U : Matrix (Qubits q) (Qubits q) ℂ)
    (A : Section5IntegerMatrix (2^q)) (hA : A.Bounded 5)
    (hU : Matrix.reindex (bitsEquivFin q) (bitsEquivFin q) U =
      (5:ℂ)⁻¹ • A.toRational.toComplex) :
    ∃ B : Section5IntegerMatrix (2^b), B.Bounded 5 ∧
      Matrix.reindex (bitsEquivFin b) (bitsEquivFin b) (embedOp U e) =
        (5:ℂ)⁻¹ • B.toRational.toComplex := by sorry
