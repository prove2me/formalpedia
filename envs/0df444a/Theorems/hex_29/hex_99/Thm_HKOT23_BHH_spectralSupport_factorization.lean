-- Prove2me | Theorems.hex_29.hex_99.Thm_HKOT23_BHH_spectralSupport_factorization
-- name    : HKOT23.BHH.spectralSupport_factorization
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:30:24.206032+00:00
-- url     : https://prove2.me/theorems/29990c0e-2e36-5eff-99d9-d80a75c86b09
-- title:
--   Factorization of a Hermitian spectral support projection
-- statement:
--   Let $I$ be a finite index set and let $A\in\mathbb C^{I\times I}$ be Hermitian. There is a matrix $R\in\mathbb C^{I\times I}$ such that
--   $$AR=\operatorname{supp}(A),$$
--   where $\operatorname{supp}(A)$ is the orthogonal spectral projection onto the nonzero eigenspaces of $A$. This gives the range inclusion needed to identify spectral support with a frame span projection.
-- source:
--   Local Lean source: `Solutions/HKOT23BHHSupportRange.lean`, lines 29–52 (module `Solutions.HKOT23BHHSupportRange`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.spectralSupport_factorization {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    ∃ R : Matrix I I ℂ,A*R=HKOT23.BHH.spectralSupport A hA := by sorry
