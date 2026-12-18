-- Prove2me | Theorems.hex_3d.hex_b0.Thm_NestedCollisionTS_lemma_8_4
-- name    : NestedCollisionTS.lemma_8_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:18.864274+00:00
-- url     : https://prove2.me/theorems/3db04e16-7267-5472-878c-2e32e3779358
-- title:
--   Lemma 8.4 — the ratios P^{uniform,(k)}/P^{uniform,(k−1)} are non-decreasing in k
-- statement:
--   **Lemma 8.4** (arXiv:2602.23763v3, p. 41; [Liu22, Corollary 6.10]). For $k\ge2$,
--   $$\frac{P^{\mathsf{uniform},(k)}_{\mathsf{FlipTest}}}{P^{\mathsf{uniform},(k-1)}_{\mathsf{FlipTest}}}\le\frac{P^{\mathsf{uniform},(k+1)}_{\mathsf{FlipTest}}}{P^{\mathsf{uniform},(k)}_{\mathsf{FlipTest}}}.$$
--
--   Differences from the source:
--   - encoding: 𝒜' a unitary on XUWARD with PhO queries and Output operations (p. 38) → a list of unitaries on Q × A, PhO queries and Output operations, each reading x, u through a port into Q × A; Gen the Householder reflection mapping |0⟩ to the uniform superposition; reason: format of the registers; every quantity uses Gen only on |0⟩_S and through Gen† followed by Π_reset or a norm
--   - encoding: ratios of probabilities → real division, with x/0 = 0; reason: a zero denominator forces a zero numerator (the numerator event is contained in the denominator event)
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Lemma 8.4, p. 41

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Lemma 8.4** (arXiv:2602.23763v3, p. 41; [Liu22, Corollary 6.10], proved in Appendix A). For
`k ≥ 2`,
`P^{uniform,(k)}_{FlipTest} / P^{uniform,(k-1)}_{FlipTest} ≤ P^{uniform,(k+1)}_{FlipTest} / P^{uniform,(k)}_{FlipTest}`.
(A quotient with zero denominator is `0` in Lean; `P^{uniform,(k)}` is non-increasing in `k`, so a
zero denominator makes the numerator zero too.) -/
theorem lemma_8_4 {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ} [NeZero M] (A' : AdvAlg Q M l n)
    (yH : DStd M n → Fin (2 ^ n)) (k : ℕ) (hk : 2 ≤ k) :
    pUniform A' yH k / pUniform A' yH (k - 1) ≤
      pUniform A' yH (k + 1) / pUniform A' yH k := by sorry

end NestedCollisionTS
