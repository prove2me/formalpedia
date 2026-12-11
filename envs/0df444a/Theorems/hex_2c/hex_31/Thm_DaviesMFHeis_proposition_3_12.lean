-- Prove2me | Theorems.hex_2c.hex_31.Thm_DaviesMFHeis_proposition_3_12
-- name    : DaviesMFHeis.proposition_3_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:03.749933+00:00
-- url     : https://prove2.me/theorems/2c312333-2c3e-5621-b29f-8d91afbad6d4
-- title:
--   Proposition 3.12 — $\ker\mathcal L_{su(2)}=\mathrm{comm}(SU(2))$ and $\mathrm{gap}(\mathcal L_{su(2)})=1$
-- statement:
--   **Proposition 3.12.** Let $\mathcal L_{su(2)}(X)=-\frac12\sum_{\alpha}[S^\alpha_{\rm tot},[S^\alpha_{\rm tot},X]]$ on $n\ge1$ qubits. Then
--
--   $$\ker(\mathcal L_{su(2)})=\mathrm{comm}(SU(2))\qquad\text{and}\qquad \mathrm{gap}(\mathcal L_{su(2)})=1,$$
--
--   where $\mathrm{comm}(SU(2))$ is the set of observables commuting with every $U^{\otimes n}$, $U\in SU(2)$, and the gap is the smallest nonzero eigenvalue of $-\mathcal L_{su(2)}$.
--
--   It is the spectral input of the low-temperature bound (Theorem 3.11).
--
--   Differences from the source:
--   - encoding: L_{su(2)} = Σ_α L_{S^α_tot} (Davies generator of the total spins, Eq. (3.31)) → the right-hand side of (3.31), −½ Σ_α [S^α_tot, [S^α_tot, X]]; reason: (3.31) states the equality; it holds because [S^α_tot, H] = 0 and γ_M(0) = 1
--   - encoding: gap = smallest nonzero eigenvalue of −L (p. 6) → gap valued in EReal: the infimum of −Re μ over the nonzero eigenvalues μ of L (⊤ if there is none); reason: the eigenvalues of the KMS self-adjoint generators are real, so −Re μ is the eigenvalue of −L; EReal only fixes the value on an empty set
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Proposition 3.12, p. 15

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Proposition 3.12** (p. 15). `ker(L_{su(2)}) = comm(SU(2))` and `gap(L_{su(2)}) = 1`. -/
theorem proposition_3_12 (n : ℕ) (hn : 1 ≤ n) :
    LinearMap.ker (Lsu2 n) = commSU2 n ∧ gap (Lsu2 n) = 1 := by sorry

end DaviesMFHeis
