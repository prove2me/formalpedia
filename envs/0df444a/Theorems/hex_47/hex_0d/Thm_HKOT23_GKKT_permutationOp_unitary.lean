-- Prove2me | Theorems.hex_47.hex_0d.Thm_HKOT23_GKKT_permutationOp_unitary
-- name    : HKOT23.GKKT.permutationOp_unitary
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:04.654975+00:00
-- url     : https://prove2.me/theorems/470db679-9398-529a-abe6-8c2dc89e494d
-- title:
--   Tensor-factor permutation matrices are unitary
-- statement:
--   For natural numbers $d,r$ and a permutation $\pi\in S_r$, the matrix $P_\pi=\operatorname{permutationOp}(d,r,\pi)$ on the word basis $\{0,\ldots,d-1\}^{\{0,\ldots,r-1\}}$ is unitary:
--   $$P_\pi P_\pi^*=P_\pi^*P_\pi=I.$$
--
--   This establishes the norm and adjoint properties of the permutation representation used in Haar moments and Schur–Weyl analysis.
-- source:
--   Local proved source: [Solutions/HKOT23PermutationUnitary.lean, lines 7–26](/home/krivi/internship/lean/Solutions/HKOT23PermutationUnitary.lean:7) (source module Solutions.HKOT23PermutationUnitary). Local permutation-representation unitarity lemma for the Schur–Weyl/Haar moment calculation; Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Mathlib
set_option autoImplicit false
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.permutationOp_unitary (d r : ℕ) (π : Equiv.Perm (Fin r)) :
    IncoherentPurity.Adaptive.permutationOp d r π ∈
      Matrix.unitaryGroup (Fin r → Fin d) ℂ := by sorry
