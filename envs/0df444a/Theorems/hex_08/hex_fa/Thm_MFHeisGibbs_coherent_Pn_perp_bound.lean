-- Prove2me | Theorems.hex_08.hex_fa.Thm_MFHeisGibbs_coherent_Pn_perp_bound
-- name    : MFHeisGibbs.coherent_Pn_perp_bound
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T04:43:33.520564+00:00
-- url     : https://prove2.me/theorems/08fa5948-d1dc-5ece-8e8d-44e76e3eccb0
-- title:
--   Coherent Dirichlet-form lower bound on the complement of the permutation sector
-- statement:
--   For the mean-field Heisenberg model on $n\ge2$ qubits, $\beta\ge0$ and a continuous filter $h$ with the KMS relation and $m_h>0$, every $X$ in the Hilbert–Schmidt complement $P_n^{\perp}$ of the permutation-symmetric sector satisfies
--   $$\frac{m_h^4}{54\,N_h^2}\,\|X\|_\rho^2\le\mathcal E_C^{h}(X).$$
--   This is exactly the spectral-gap content of Theorem 2 (clauses 1–2) of Raikovich–Mák–Czabán–Gilyén on $P_n^\perp$, isolated as the only input of Corollary 6, clause (131), that depends on Theorem 2.

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_f8.hex_e2.Def_MFHeisGibbs_KMS

namespace MFHeisGibbs

/-- **Coherent bound on `P_n^⊥`** (the part of Theorem 2 used in (131) of Corollary 6), Raikovich,
Mák, Czabán, Gilyén, arXiv:2610.06818 (version dated November 3, 2026, sha256 164d57ba…), p.15,
(46)–(47). For `β ≥ 0`, `h` continuous with the KMS relation (no normalization), `m_h > 0`, `n ≥ 2`
and `X ∈ P_n^⊥`: `(m_h⁴/(54 N_h²)) ∥X∥²_ρ ≤ E_C^h(X)`. -/
theorem coherent_Pn_perp_bound (h : ℝ → ℂ) (hh : KMSRel h) (β : ℝ) (hβ : 0 ≤ β)
    (hm : 0 < mf β h) (n : ℕ) (hn : 2 ≤ n) (X : Op n) (hX : X ∈ hsPerp (Pn n)) :
    mf β h ^ 4 / (54 * Nf β h ^ 2) * kmsNormSq β X ≤ dirichlet β (LC β h n) X := by sorry

end MFHeisGibbs
