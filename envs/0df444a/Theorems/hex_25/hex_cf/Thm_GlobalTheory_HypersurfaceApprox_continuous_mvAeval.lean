-- Prove2me | Theorems.hex_25.hex_cf.Thm_GlobalTheory_HypersurfaceApprox_continuous_mvAeval
-- name    : GlobalTheory.HypersurfaceApprox.continuous_mvAeval
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:23:06.460092+00:00
-- url     : https://prove2.me/theorems/25cfbe6e-30db-4a95-a93a-13f48a02e8b9
-- title:
--   Hypersurface Approx: continuous mv Aeval
-- statement:
--   The Hypersurface Approx construction uses the continuous mv Aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicAlgebraicApproximation.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicAlgebraicApproximation.lean#L6-L12

import Mathlib
import Definitions.hex_e7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicAlgebraicApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Topology
open GlobalTheory GlobalTheory.HypersurfaceApprox

theorem GlobalTheory.HypersurfaceApprox.continuous_mvAeval {K : Type*} [CommRing K] {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [Algebra K R] {d : ℕ} (c : MvPolynomial (Fin d) K) :
    Continuous (fun y : Fin d → R => MvPolynomial.aeval y c) := by sorry
