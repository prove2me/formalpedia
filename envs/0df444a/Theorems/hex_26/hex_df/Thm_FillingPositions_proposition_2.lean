-- Prove2me | Theorems.hex_26.hex_df.Thm_FillingPositions_proposition_2
-- name    : FillingPositions.proposition_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:27:52.162946+00:00
-- url     : https://prove2.me/theorems/26df09cd-758c-5f66-9faa-e740e1aa3a44
-- title:
--   Proposition 2 — every feasible common lottery is implemented by capped random priority CRP(s(a))
-- statement:
--   Fix a feasible common lottery $a$ and its accepted masses $s(a)$. In the capped random priority mechanism $\mathrm{CRP}(s(a))$ of Definition 2, the probability that an agent with outside option $\theta_i$ receives position $x_k$ is $a(x_k;\theta_i)$, for all $i,k$.
--
--   Differences from the source:
--   - encoding: the probability that an agent with outside option θ_i receives x_k in CRP(s) → the Lebesgue measure of the lottery numbers in [0,1] with which a type-θ_i agent is assigned x_k by Definition 2's step rule; reason: lottery numbers are uniform on [0,1] (Definition 2); same instances
--   - reading: t*_x(m) is 'the' threshold at which the remaining quota equals the counted measure → the least such value in [t*(m−1), 1], and 1 if none; reason: the threshold is unique for a position with positive quota; for quota 0 any choice up to t*(m−1) removes the position without assigning anyone
--   - encoding: types and positions on the grid {0, 1/(N−1), …, 1}, lotteries in Δ(X ∪ {∅}) → indices Fin N with 2 ≤ N, a i k = a(x_k; θ_i), sub-probability vectors (nonnegative, total ≤ 1); reason: Lean convention; every instance of the model is covered
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Proposition 2, p. 20

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model
import Definitions.hex_02.hex_42.Def_FillingPositions_CRP

namespace FillingPositions

/-- **Proposition 2** (Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Proposition 2, p. 20). Fix a feasible common lottery `a` and its
allocation vector `s(a)`. In `CRP(s(a))`, the probability that an agent with outside option
`θ_i` receives position `x_k` is `a(x_k; θ_i)`.

**Formalization Note.** `CRP(s)` is Definition 2's step rule (`crpStep`, thresholds on lottery
numbers uniform on `[0,1]`, a mass `D f(θ_i)` of agents of type `θ_i`), not its closed-form
outcome; the probability is the Lebesgue measure of the lottery numbers in `[0,1]` with which a
type-`θ_i` agent is assigned `x_k` (`crpProb`). The proof's "`t*_{x_{N−1}}(1) = s_{N−1}`" (p. 49
discussion) is a notation slip for `s_{N−1}/(D F(x_{N−1}))`; it does not enter the statement. -/
theorem proposition_2 {N : ℕ} (hN : 2 ≤ N) (f g : Fin N → ℝ) (hf : IsFullSupportPMF f) (hg : IsPMF g)
    (D : ℝ) (hD : 0 < D) (a : Mechanism N) (ha : IsFeasible f g D a) (hcl : IsCommonLottery a) :
    ∀ i k : Fin N, crpProb f D (acceptedMass f D a) i k = a i k := by sorry

end FillingPositions
