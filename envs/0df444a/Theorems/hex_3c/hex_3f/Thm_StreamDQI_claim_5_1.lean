-- Prove2me | Theorems.hex_3c.hex_3f.Thm_StreamDQI_claim_5_1
-- name    : StreamDQI.claim_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:43.46104+00:00
-- url     : https://prove2.me/theorems/3c3fb11f-782b-5b62-8838-0ab0a0a09b82
-- title:
--   Claim 5.1 (proof of Theorem 1.6) (p. 21): equal syndromes force block distance at least n/2 + 1
-- statement:
--   Let $q\ge3$ be prime, $\ell\ge1$, $n=q-1$, $K=\ell n/2$, $a_i=i\in\mathbb F_q^\times$. If $e\ne e'\in\Sigma^n$ satisfy $G_He=G_He'$, then $\mathrm{wt}(e-e')\ge n/2+1$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2610.01902v2, Claim 5.1, p. 21

import Mathlib
import Definitions.hex_80.hex_88.Def_StreamDQI_Hermite

set_option autoImplicit false

namespace StreamDQI

/-- **Claim 5.1** (arXiv:2610.01902v2, p. 21). Let `q ≥ 3` be prime, `ℓ ≥ 1`, `n = q − 1`,
`K = ℓ n / 2` and `a_i = i ∈ 𝔽_q^×`. If two distinct error words `e ≠ e' ∈ Σ^n` have the same
syndrome `G_H e = G_H e'`, then their block distance is at least `n/2 + 1`:
`wt(e − e') ≥ n/2 + 1`. -/
theorem claim_5_1 (q ℓ : ℕ) [Fact q.Prime] (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ)
    (e e' : Fin (q - 1) → Sym q ℓ) (hne : e ≠ e')
    (hsyn : GH (Kdim q ℓ) (evalPt q) e = GH (Kdim q ℓ) (evalPt q) e') :
    (q - 1) / 2 + 1 ≤ blockWt (e - e') := by sorry

end StreamDQI
