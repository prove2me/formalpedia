-- Prove2me | Theorems.hex_44.hex_3e.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_qp_encoder_poly
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.qp_encoder_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:12:51.065663+00:00
-- url     : https://prove2.me/theorems/443ee905-bf4c-4d2f-98c3-aa94a389b351
-- title:
--   The FGHS25 QP is computable in polynomial time
-- statement:
--   The instance map of Proposition 3.1 is polynomial-time computable: there is a polynomial-time computable $f$ on binary strings such that for every valid circuit $C$ and all rationals $\varepsilon,\delta'>0$, $f$ maps the encoding of $(C,\varepsilon,\delta')$ to the encoding of the quadratic program $p$ of FGHS25 §3.1 (with $\delta=\min\{\delta'/(8K^2),1/(32K^2)\}$).
--
--   This is the 'clearly, this can be done in polynomial time' step of the proof of Proposition 3.1: the entries of the Hessian and the linear part are sums of at most $n$ terms of the form $\delta^i\cdot(\text{products of gate coefficients and }K)$, all of polynomial bit size.
--
--   **Formalization Note** Polynomial time is the platform's Cook-machine `PolyTime`; the input is `encTL gates ε δ'` and the output `encQuadratic (fghsQuad gates δ')`.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, proof of Proposition 3.1 (p. 16: 'Clearly, this can be done in polynomial time')

import Mathlib
import Definitions.hex_a3.hex_57.Def_NetworkEquilibriumCLS_LinearNash_FGHS25QP

namespace NetworkEquilibriumCLS.LinearNash.FGHS25

theorem qp_encoder_poly : ∃ f : List Bool → List Bool, PolyTime f ∧
    ∀ (gates : List TLGate) (ε δ' : ℚ), TLValid gates → 0 < ε → 0 < δ' →
      f (encTL gates ε δ') = encQuadratic (fghsQuad gates δ') := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25
